// Copyright (c) 2015, Google Inc.
// SPDX-License-Identifier: ISC

//go:build ignore

package main

import (
	"bytes"
	"context"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"github.com/aws/aws-lc/util/testconfig"
	"github.com/aws/aws-lc/util/testresult"
)

// TODO(davidben): Link tests with the malloc shim and port -malloc-test to this runner.

var (
	useValgrind     = flag.Bool("valgrind", false, "If true, run code under valgrind")
	valgrindSuppDir = flag.String("valgrind-supp-dir", ".", "The directory where Valgrind suppression files can be found.")
	useCallgrind    = flag.Bool("callgrind", false, "If true, run code under valgrind to generate callgrind traces.")
	useGDB          = flag.Bool("gdb", false, "If true, run BoringSSL code under gdb")
	useSDE          = flag.Bool("sde", false, "If true, run BoringSSL code under Intel's SDE for each supported chip")
	sslTests        = flag.Bool("ssl-tests", true, "If true, run BoringSSL tests against libssl")
	sdePath         = flag.String("sde-path", "sde", "The path to find the sde binary.")
	sdeCPUList      = flag.String("sde-cpus", "", "A comma-separated list of SDE CPU codes to test (e.g. 'hsw,bdw,icl'). If empty, a default list of CPUs is used.")
	buildDir        = flag.String("build-dir", "build", "The build directory to run the tests from.")
	numWorkers      = flag.Int("num-workers", defaultNumWorkers(), "Runs the given number of workers when testing.")
	jsonOutput      = flag.String("json-output", "", "The file to output JSON results to.")
	mallocTest      = flag.Int64("malloc-test", -1, "If non-negative, run each test with each malloc in turn failing from the given number onwards.")
	mallocTestDebug = flag.Bool("malloc-test-debug", false, "If true, ask each test to abort rather than fail a malloc. This can be used with a specific value for --malloc-test to identity the malloc failing that is causing problems.")
	noUnwindTests   = flag.Bool("no-unwind-tests", false, "If true, pass --no_unwind_tests to test binaries to disable unwind testing")
)

// CI job-level sharding support. When AWS_LC_TEST_TOTAL_SHARDS > 1 and
// AWS_LC_TEST_SHARD_INDEX is set, the expanded test list is partitioned
// across multiple CI jobs so that each job completes in a fraction of the
// original wall-clock time. AWS_LC_VALGRIND_TOTAL_SHARDS and
// AWS_LC_VALGRIND_SHARD_INDEX are accepted as aliases.
//
// Natively and under Valgrind, the total number of GTest shards for
// GTest-sharded tests (shard: true in all_tests.json) is multiplied by
// ciJobCount, and each job runs a contiguous block of numWorkers shards.
// Under SDE, every (test, CPU) pair is a separate task and each GTest-sharded
// test is split into ciJobCount GTest shards per CPU, because a single
// crypto_test run under SDE can take most of an hour. Remaining tasks are
// distributed round-robin across jobs.
//
// This is distinct from numWorkers, which controls per-machine parallelism
// (goroutines within a single job). ciJobCount controls how many separate
// CI machines share the overall test workload.
var (
	ciJobIndex int
	ciJobCount int
)

func defaultNumWorkers() int {
	if n := getEnvInt("AWS_LC_NUM_TEST_WORKERS", 0); n > 0 {
		return n
	}
	return runtime.NumCPU()
}

func getEnvInt(name string, defaultVal int) int {
	s := os.Getenv(name)
	if s == "" {
		return defaultVal
	}
	v, err := strconv.Atoi(s)
	if err != nil {
		return defaultVal
	}
	return v
}

// shardEnv returns the value of the first of |names| that is set, and that
// variable's name. Unlike getEnvInt, it exits on a non-integer value: falling
// back to a default would make a job silently run the wrong share of the tests.
func shardEnv(names ...string) (int, string) {
	for _, name := range names {
		s := os.Getenv(name)
		if s == "" {
			continue
		}
		v, err := strconv.Atoi(s)
		if err != nil {
			fmt.Printf("Invalid job shard config: %s=%q is not an integer\n", name, s)
			os.Exit(1)
		}
		return v, name
	}
	return 0, names[0]
}

func initJobSharding() {
	var indexName, countName string
	ciJobIndex, indexName = shardEnv("AWS_LC_TEST_SHARD_INDEX", "AWS_LC_VALGRIND_SHARD_INDEX")
	ciJobCount, countName = shardEnv("AWS_LC_TEST_TOTAL_SHARDS", "AWS_LC_VALGRIND_TOTAL_SHARDS")

	if ciJobCount > 1 {
		if ciJobIndex < 0 || ciJobIndex >= ciJobCount {
			fmt.Printf("Invalid job shard config: %s=%d, %s=%d\n",
				indexName, ciJobIndex, countName, ciJobCount)
			os.Exit(1)
		}
		fmt.Printf("Job-level sharding enabled: job %d of %d\n", ciJobIndex, ciJobCount)
	}
}

type test struct {
	testconfig.Test

	shard, numShards int
	// cpu, if not empty, contains a code to simulate. For SDE, run `sde64
	// -help` to get a list of these codes. For ARM, see gtest_main.cc for
	// the supported values.
	cpu string
}

type result struct {
	Test     test
	Passed   bool
	Error    error
	Duration time.Duration
}

// Default list of CPU codes that are compatible with MSVC
var defaultCPUs = []string{
	"p4p", // Pentium4 Prescott
	"mrm", // Merom
	"pnr", // Penryn
	"hsw", // Haswell
	"bdw", // Broadwell
	"slt", // Saltwell
	"skl", // Skylake
	"cnl", // Cannon Lake
	"icl", // Ice Lake
	"skx", // Skylake server
	"clx", // Cascade Lake
	"cpx", // Cooper Lake
	"icx", // Ice Lake server
	"tgl", // Tiger Lake
	"snb", // Sandy Bridge
	"ivb", // Ivy Bridge
}

// List of CPUs that do not support AVX instructions and thus are incompatible with modern MSVC runtime libraries (2022+)
var cpusWithNoAVXSupport = []string{
	"slm", // Silvermont
	"glm", // Goldmont
	"glp", // Goldmont Plus
	"nhm", // Nehalem
	"tnt", // Tremont
	"wsm", // Westmere
}

var sdeCPUs []string

func initSDECPUs() {
	if *sdeCPUList != "" {
		sdeCPUs = strings.Split(*sdeCPUList, ",")
		return
	}
	sdeCPUs = append([]string{}, defaultCPUs...)
	if runtime.GOOS == "windows" {
		cmd := exec.Command("cmd", "/C", "ver")
		output, err := cmd.Output()
		if err != nil {
			return
		}

		verOutput := strings.ToLower(string(output))

		// Modern MSVC runtime libraries (Windows Server 2022 and newer) assumes a minimum level of AVX support. Some old CPUs do not support AVX.
		if isWindowsOlderThan2022(verOutput) {
			sdeCPUs = append(sdeCPUs, cpusWithNoAVXSupport...)
		} else {
			fmt.Printf("Running on Windows 2022 or newer. Removed old CPUs lacking AVX support that Windows 2022+ may use.\n")
		}
	}
}

func isWindowsOlderThan2022(verOutput string) bool {
	re := regexp.MustCompile(`(\d+\.\d+\.\d+(?:\.\d+)*)`)
	matches := re.FindStringSubmatch(verOutput)

	if len(matches) < 2 {
		fmt.Printf("Could not parse Windows version. Testing all CPUs to ensure maximum coverage.")
		return true
	}

	version := matches[1]

	// Windows Server 2022 has version number 10.0.20348
	return version < "10.0.20"
}

func targetArchMatchesRuntime(target string) bool {
	if (target == "") ||
		(target == "x86" && runtime.GOARCH == "amd64") ||
		(target == "arm" && (runtime.GOARCH == "arm" || runtime.GOARCH == "arm64")) {
		return true
	}
	return false
}

func valgrindOf(ctx context.Context, dbAttach bool, supps []string, path string, args ...string) (context.Context, *exec.Cmd) {
	valgrindArgs := []string{"--error-exitcode=99", "--track-origins=yes", "--leak-check=full", "--trace-children=yes", "--quiet"}
	for _, supp := range supps {
		valgrindArgs = append(valgrindArgs, "--suppressions="+*valgrindSuppDir+"/"+supp)
	}
	if dbAttach {
		valgrindArgs = append(valgrindArgs, "--db-attach=yes", "--db-command=xterm -e gdb -nw %f %p")
	}
	valgrindArgs = append(valgrindArgs, path)
	valgrindArgs = append(valgrindArgs, args...)

	return ctx, exec.CommandContext(ctx, "valgrind", valgrindArgs...)
}

func callgrindOf(ctx context.Context, path string, args ...string) (context.Context, *exec.Cmd) {
	valgrindArgs := []string{"-q", "--tool=callgrind", "--dump-instr=yes", "--collect-jumps=yes", "--callgrind-out-file=" + *buildDir + "/callgrind/callgrind.out.%p"}
	valgrindArgs = append(valgrindArgs, path)
	valgrindArgs = append(valgrindArgs, args...)

	return ctx, exec.CommandContext(ctx, "valgrind", valgrindArgs...)
}

func gdbOf(ctx context.Context, path string, args ...string) (context.Context, *exec.Cmd) {
	xtermArgs := []string{"-e", "gdb", "--args"}
	xtermArgs = append(xtermArgs, path)
	xtermArgs = append(xtermArgs, args...)

	return ctx, exec.CommandContext(ctx, "xterm", xtermArgs...)
}

func sdeOf(ctx context.Context, cpu, path string, args ...string) (context.Context, context.CancelFunc, *exec.Cmd) {
	sdeArgs := []string{"-" + cpu}
	// The kernel's vdso code for gettimeofday sometimes uses the RDTSCP
	// instruction. Although SDE has a -chip_check_vsyscall flag that
	// excludes such code by default, it does not seem to work. Instead,
	// pass the -chip_check_exe_only flag which retains test coverage when
	// statically linked and excludes the vdso.
	if cpu == "p4p" || cpu == "pnr" || cpu == "mrm" || cpu == "slt" {
		sdeArgs = append(sdeArgs, "-chip_check_exe_only")
	}
	sdeArgs = append(sdeArgs, "--", path)
	sdeArgs = append(sdeArgs, args...)

	// TODO(CryptoAlg-2154):SDE+ASAN tests will hang without exiting if tests pass for an unknown reason.
	// Current workaround is to manually cancel the run after 40 minutes and check the output.
	ctx, cancel := context.WithTimeout(ctx, 2400*time.Second)

	return ctx, cancel, exec.CommandContext(ctx, *sdePath, sdeArgs...)
}

var (
	errMoreMallocs = errors.New("child process did not exhaust all allocation calls")
	errTestSkipped = errors.New("test was skipped")
	errTestHanging = errors.New("test hangs without exiting")
)

// reportSeq uniquely identifies each gtest JSON report file.
var reportSeq int64

func runTestOnce(test test, mallocNumToFail int64) (passed bool, err error) {
	prog := filepath.Join(*buildDir, test.Cmd[0])
	args := append([]string{}, test.Cmd[1:]...)
	if *noUnwindTests {
		args = append(args, "--no_unwind_tests")
	}

	if *useValgrind && test.ValgrindFilter != "" {
		args = append(args, "--gtest_filter="+test.ValgrindFilter)
	}

	var cmd *exec.Cmd
	var cancel context.CancelFunc

	ctx := context.Background()

	if *useValgrind {
		ctx, cmd = valgrindOf(ctx, false, test.ValgrindSupp, prog, args...)
	} else if *useCallgrind {
		ctx, cmd = callgrindOf(ctx, prog, args...)
	} else if *useGDB {
		ctx, cmd = gdbOf(ctx, prog, args...)
	} else if *useSDE {
		// SDE is neither compatible with the unwind tester nor automatically
		// detected.
		args = append(args, "--no_unwind_tests")
		ctx, cancel, cmd = sdeOf(ctx, test.cpu, prog, args...)
		cmd.Env = append(cmd.Env, "RUNTIME_EMULATION_SDE=1")
		defer cancel()
	} else {
		cmd = exec.CommandContext(ctx, prog, args...)
	}
	if test.Env != nil || test.numShards != 0 {
		// Keep variables already set above, such as RUNTIME_EMULATION_SDE, which
		// tests use to skip cases that cannot run under SDE.
		cmd.Env = append(os.Environ(), cmd.Env...)
	}
	if test.Env != nil {
		cmd.Env = append(cmd.Env, test.Env...)
	}
	if test.numShards != 0 {
		cmd.Env = append(cmd.Env, fmt.Sprintf("GTEST_SHARD_INDEX=%d", test.shard))
		cmd.Env = append(cmd.Env, fmt.Sprintf("GTEST_TOTAL_SHARDS=%d", test.numShards))
	}
	// Write per-test-case gtest JSON report if report dir is set.
	// Report generation is a diagnostic aid, so on error we warn and skip the report
	// rather than failing the test run.
	if reportDir := os.Getenv("GTEST_REPORT_DIR"); reportDir != "" {
		if err := os.MkdirAll(reportDir, 0755); err != nil {
			fmt.Fprintf(os.Stderr, "Warning: could not create GTEST_REPORT_DIR %q: %v; skipping timing report\n", reportDir, err)
		} else {
			binName := filepath.Base(prog)
			reportFile := filepath.Join(reportDir, fmt.Sprintf("%s_shard_%d_%d_%d.json",
				binName, test.shard, os.Getpid(), atomic.AddInt64(&reportSeq, 1)))
			if cmd.Env == nil {
				cmd.Env = make([]string, len(os.Environ()))
				copy(cmd.Env, os.Environ())
			}
			cmd.Env = append(cmd.Env, fmt.Sprintf("GTEST_OUTPUT=json:%s", reportFile))
		}
	}
	var outBuf bytes.Buffer
	cmd.Stdout = &outBuf
	cmd.Stderr = &outBuf
	if mallocNumToFail >= 0 {
		cmd.Env = os.Environ()
		cmd.Env = append(cmd.Env, "MALLOC_NUMBER_TO_FAIL="+strconv.FormatInt(mallocNumToFail, 10))
		if *mallocTestDebug {
			cmd.Env = append(cmd.Env, "MALLOC_ABORT_ON_FAIL=1")
		}
		cmd.Env = append(cmd.Env, "MALLOC_CHECK_=1")
	}

	if err := cmd.Start(); err != nil {
		return false, err
	}

	if err := cmd.Wait(); err != nil {
		var exitError *exec.ExitError
		if errors.As(err, &exitError) {
			switch exitError.Sys().(syscall.WaitStatus).ExitStatus() {
			case 88:
				return false, errMoreMallocs
			case 89:
				fmt.Print(string(outBuf.Bytes()))
				return false, errTestSkipped
			}
			select {
			case <-ctx.Done():
				if errors.Is(ctx.Err(), context.DeadlineExceeded) {
					return testPass(outBuf), errTestHanging
				} else if ctx.Err() != nil {
					return false, ctx.Err()
				}
			default:
				// Nothing
			}
		}
		fmt.Print(string(outBuf.Bytes()))
		return false, err
	}

	return testPass(outBuf), nil
}

func testPass(outBuf bytes.Buffer) bool {
	// Account for Windows line-endings.
	stdout := bytes.Replace(outBuf.Bytes(), []byte("\r\n"), []byte("\n"), -1)

	if bytes.HasSuffix(stdout, []byte("PASS\n")) &&
		(len(stdout) == 5 || stdout[len(stdout)-6] == '\n') {
		return true
	}

	// Also accept a googletest-style pass line. This is left here in
	// transition until the tests are all converted and this script made
	// unnecessary.
	if bytes.Contains(stdout, []byte("\n[  PASSED  ]")) {
		return true
	}

	fmt.Print(string(outBuf.Bytes()))
	return false
}

func runTest(test test) (bool, error) {
	if *mallocTest < 0 {
		return runTestOnce(test, -1)
	}

	for mallocNumToFail := int64(*mallocTest); ; mallocNumToFail++ {
		if passed, err := runTestOnce(test, mallocNumToFail); err != errMoreMallocs {
			if err != nil {
				err = fmt.Errorf("at malloc %d: %s", mallocNumToFail, err)
			}
			return passed, err
		}
	}
}

func fileExists(filename string) bool {
	_, err := os.Stat(filename)
	return err == nil
}

// setWorkingDirectory walks up directories as needed until the current working
// directory is the top of a BoringSSL checkout.
func setWorkingDirectory() {
	for i := 0; i < 64; i++ {
		if fileExists("BUILDING.md") {
			return
		}
		os.Chdir("..")
	}

	panic("Couldn't find BUILDING.md in a parent directory!")
}

func worker(tests <-chan test, results chan<- result, done *sync.WaitGroup) {
	defer done.Done()
	for test := range tests {
		start := time.Now()
		passed, err := runTest(test)
		results <- result{test, passed, err, time.Since(start)}
	}
}

func (t test) shortName() string {
	return strings.Join(t.Cmd, " ") + t.shardMsg() + t.cpuMsg() + t.envMsg()
}

func SpaceIf(returnSpace bool) string {
	if !returnSpace {
		return ""
	}
	return " "
}

func (t test) longName() string {
	return strings.Join(t.Env, " ") + SpaceIf(len(t.Env) != 0) + strings.Join(t.Cmd, " ") + t.shardMsg() + t.cpuMsg()
}

func (t test) shardMsg() string {
	if t.numShards == 0 {
		return ""
	}

	return fmt.Sprintf(" [shard %d/%d]", t.shard+1, t.numShards)
}

func (t test) cpuMsg() string {
	if len(t.cpu) == 0 {
		return ""
	}

	return fmt.Sprintf(" (for CPU %q)", t.cpu)
}

func (t test) envMsg() string {
	if len(t.Env) == 0 {
		return ""
	}

	return " (custom environment)"
}

func (t test) getGTestShards() ([]test, error) {
	if *numWorkers == 1 || !t.Shard {
		return []test{t}, nil
	}

	totalShards := *numWorkers
	if ciJobCount > 1 {
		totalShards = *numWorkers * ciJobCount
	}

	shards := make([]test, totalShards)
	for i := range shards {
		shards[i] = t
		shards[i].shard = i
		shards[i].numShards = totalShards
	}

	return shards, nil
}

// libsslDirs are the build directories CMake only adds when BUILD_LIBSSL is on.
// The test binaries they contain do not exist in a libssl-off build, so running
// them would fail to exec rather than report a test failure.
var libsslDirs = []string{"ssl/", "tool/", "tool-openssl/"}

// needsLibSSL reports whether the test binary at |prog| is only built when
// libssl is enabled.
func needsLibSSL(prog string) bool {
	for _, dir := range libsslDirs {
		if strings.HasPrefix(prog, dir) {
			return true
		}
	}
	return false
}

// sdeTasks expands |t| into one task per SDE CPU, further split into GTest
// shards when job-level sharding is enabled and |t| is GTest-sharded.
func sdeTasks(t test) []test {
	numShards := 1
	if ciJobCount > 1 && t.Shard {
		numShards = ciJobCount
	}
	var tasks []test
	for _, cpu := range sdeCPUs {
		for shard := 0; shard < numShards; shard++ {
			task := t
			task.cpu = cpu
			if numShards > 1 {
				task.shard = shard
				task.numShards = numShards
			}
			tasks = append(tasks, task)
		}
	}
	return tasks
}

// shouldRunInThisJob determines whether a test should be executed by the
// current CI job. For GTest-sharded tests, each job gets a contiguous block
// of numWorkers shards. For non-sharded tests, they are distributed
// round-robin across jobs.
func shouldRunInThisJob(t test, nonShardedIdx *int) bool {
	if ciJobCount <= 1 {
		return true
	}
	if t.numShards > 0 {
		// Sharded test: each job gets shards [ciJobIndex*numWorkers, (ciJobIndex+1)*numWorkers)
		return t.shard / *numWorkers == ciJobIndex
	}
	// Non-sharded test: distribute round-robin across jobs
	idx := *nonShardedIdx
	*nonShardedIdx++
	return idx%ciJobCount == ciJobIndex
}

func main() {
	flag.Parse()
	setWorkingDirectory()

	// Initialize sdeCPUs now that flags are parsed
	initSDECPUs()

	// Initialize job-level sharding from environment variables
	initJobSharding()

	testCases, err := testconfig.ParseTestConfig("util/all_tests.json")
	if err != nil {
		fmt.Printf("Failed to parse input: %s\n", err)
		os.Exit(1)
	}

	var wg sync.WaitGroup
	tests := make(chan test, *numWorkers)
	results := make(chan result, *numWorkers)

	for i := 0; i < *numWorkers; i++ {
		wg.Add(1)
		go worker(tests, results, &wg)
	}

	go func() {
		nonShardedTestIdx := 0
		sdeTaskIdx := 0
		for _, baseTest := range testCases {
			test := test{Test: baseTest}

			if !targetArchMatchesRuntime(test.TargetArch) {
				continue
			}

			if *useValgrind {
				if test.SkipValgrind {
					continue
				}
			}

			if !(*sslTests) && needsLibSSL(test.Cmd[0]) {
				continue
			}

			if *useSDE {
				if test.SkipSDE {
					continue
				}
				// Within one job, SDE already generates plenty of tasks
				// and gets slower with additional sharding, so GTest
				// sharding is only used to spread work across jobs.
				for _, task := range sdeTasks(test) {
					idx := sdeTaskIdx
					sdeTaskIdx++
					if ciJobCount > 1 && idx%ciJobCount != ciJobIndex {
						continue
					}
					tests <- task
				}
			} else {
				shards, err := test.getGTestShards()
				if err != nil {
					fmt.Printf("Error listing tests: %s\n", err)
					os.Exit(1)
				}
				for _, shard := range shards {
					if !shouldRunInThisJob(shard, &nonShardedTestIdx) {
						continue
					}
					tests <- shard
				}
			}
		}
		close(tests)

		wg.Wait()
		close(results)
	}()

	testOutput := testresult.NewResults()
	var failed, skipped []test
	for testResult := range results {
		test := testResult.Test
		args := test.Cmd

		dur := testResult.Duration.Round(time.Second)
		if testResult.Error == errTestSkipped {
			fmt.Printf("[%v] %s\n", dur, test.longName())
			fmt.Printf("%s was skipped\n", args[0])
			skipped = append(skipped, test)
			testOutput.AddSkip(test.longName())
		} else if testResult.Error == errTestHanging {
			if !testResult.Passed {
				fmt.Printf("[%v] %s\n", dur, test.longName())
				fmt.Printf("%s did not finish. Try increasing timeout.\n", args[0])
				failed = append(failed, test)
				testOutput.AddResult(test.longName(), "FAIL")
			} else {
				fmt.Printf("[%v] %s\n", dur, test.shortName())
				fmt.Printf("%s was left hanging, but actually passed\n", args[0])
				testOutput.AddResult(test.longName(), "PASS")
			}
		} else if testResult.Error != nil {
			fmt.Printf("[%v] %s\n", dur, test.longName())
			fmt.Printf("%s failed to complete: %s\n", args[0], testResult.Error)
			failed = append(failed, test)
			testOutput.AddResult(test.longName(), "CRASH")
		} else if !testResult.Passed {
			fmt.Printf("[%v] %s\n", dur, test.longName())
			fmt.Printf("%s failed to print PASS on the last line.\n", args[0])
			failed = append(failed, test)
			testOutput.AddResult(test.longName(), "FAIL")
		} else {
			fmt.Printf("[%v] %s\n", dur, test.shortName())
			testOutput.AddResult(test.longName(), "PASS")
		}
	}

	if *jsonOutput != "" {
		if err := testOutput.WriteToFile(*jsonOutput); err != nil {
			fmt.Fprintf(os.Stderr, "Error: %s\n", err)
		}
	}

	if len(skipped) > 0 {
		fmt.Printf("\n%d of %d tests were skipped:\n", len(skipped), len(testCases))
		for _, test := range skipped {
			fmt.Printf("\t%s\n", test.shortName())
		}
	}

	if len(failed) > 0 {
		fmt.Printf("\n%d of %d tests failed:\n", len(failed), len(testCases))
		for _, test := range failed {
			fmt.Printf("\t%s\n", test.shortName())
		}
		fmt.Printf("\nTo reproduce this failure locally, run with:\n")
		fmt.Printf("  AWS_LC_NUM_TEST_WORKERS=%d", *numWorkers)
		if ciJobCount > 1 {
			fmt.Printf(" AWS_LC_TEST_SHARD_INDEX=%d AWS_LC_TEST_TOTAL_SHARDS=%d", ciJobIndex, ciJobCount)
		}
		fmt.Printf(" go run util/all_tests.go -build-dir <build-dir>")
		if *useValgrind {
			fmt.Printf(" -valgrind")
		}
		if *useSDE {
			fmt.Printf(" -sde -sde-path=%s", *sdePath)
			if *sdeCPUList != "" {
				fmt.Printf(" -sde-cpus=%s", *sdeCPUList)
			}
		}
		fmt.Printf("\n")
		for _, test := range failed {
			if test.numShards > 0 {
				fmt.Printf("\nTo run the failing shard directly:\n")
				fmt.Printf("  GTEST_TOTAL_SHARDS=%d GTEST_SHARD_INDEX=%d", test.numShards, test.shard)
				if *useValgrind {
					fmt.Printf(" valgrind")
				}
				if test.cpu != "" {
					fmt.Printf(" RUNTIME_EMULATION_SDE=1 %s -%s --", *sdePath, test.cpu)
				}
				fmt.Printf(" ./<build-dir>/%s\n", test.Cmd[0])
				break
			}
		}
		os.Exit(1)
	}

	fmt.Printf("All unit tests passed!\n")
}
