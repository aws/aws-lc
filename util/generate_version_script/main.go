// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// generate_version_script reads a symbol registry file where each line is
// "<symbol_name> <version_node> [visibility]" and generates a GNU ld version
// script with proper version inheritance.
//
// Symbols are grouped by version node. Versions are sorted numerically
// (AWS_LC_1.0 < AWS_LC_1.1 < AWS_LC_2.0), and each version
// automatically inherits from its immediate predecessor. The oldest (base)
// version includes "local: *;" to hide all unlisted symbols.
//
// The optional third field is the visibility (see the visibility type below):
// PUBLIC, PRIVATE, PRIVATE_CXX, PRIVATE_CXX_CLASS, PUBLIC_CXX, or
// PUBLIC_CXX_CLASS. All symbols are included in the version script regardless of
// visibility. C++ symbols are emitted in an "extern C++" block with glob
// patterns so the linker matches their demangled C++ names.
//
// PRIVATE* symbols are internal API, exported only for AWS-LC's own libraries,
// tools and tests. They do not go in the registry's public nodes but in one
// separate private node, emitted last and inheriting from the newest public
// node; their registry version only records when they were added. Without
// -private-version the node is named "AWS_LC_PRIVATE", a placeholder that the
// checked-in .map files carry. -private-version <x.y.z> names it
// "AWS_LC_PRIVATE_<x.y.z>" instead, which is what CMake does at configure time
// with the release version (cmake/GenerateVersionScript.cmake), so the private
// node changes every release and a binary built against one release's internals
// refuses to load against another's.
//
// The -namespace flag rewrites the prefix of every version node, so a registry
// recording AWS_LC_1.0 can emit, say, MYCORP_1.0 instead. This is for consumers
// who ship a private libcrypto; the resulting symbol versions do not interoperate
// with a stock AWS-LC build.
//
// Usage:
//
//	go run ./util/generate_version_script -in crypto/libcrypto.txt -out crypto/libcrypto.map
package main

import (
	"bufio"
	"flag"
	"fmt"
	"io"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

var inFile string
var outFile string
var namespace string
var privateVersion string

func init() {
	flag.StringVar(&inFile, "in", "", "Symbol registry file (one '<symbol> <version> [visibility]' per line)")
	flag.StringVar(&outFile, "out", "", "Output GNU ld version script (.map)")
	flag.StringVar(&namespace, "namespace", "", "Rewrite version node prefixes to this namespace (default: keep the registry's)")
	flag.StringVar(&privateVersion, "private-version", "", "Name the private node <namespace>_PRIVATE_<version> (default: the <namespace>_PRIVATE placeholder)")
}

// defaultNamespace is the version-node prefix the registries record.
const defaultNamespace = "AWS_LC"

// privateNodeSuffix follows the namespace in the private node's name.
const privateNodeSuffix = "_PRIVATE"

// privateVersionPattern matches a -private-version value such as "5.18.0".
var privateVersionPattern = regexp.MustCompile(`^[0-9]+(\.[0-9]+)*$`)

// namespacePattern matches a version node namespace. A node name is
// "<namespace>_<major>.<minor>", so the namespace must be a valid linker
// identifier.
var namespacePattern = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)

// nodeNamePattern splits a node name into namespace and version, e.g.
// "AWS_LC_1.0" -> ("AWS_LC", "1.0").
var nodeNamePattern = regexp.MustCompile(`^([A-Za-z_][A-Za-z0-9_]*)_([0-9]+\.[0-9]+)$`)

// visibility classifies a symbol's linkage and export status. It is the third
// field of a registry line. Go has no native enum; the idiom is a defined
// string type with typed constants, which keeps parsing trivial (the on-disk
// value is the constant itself) while giving the compiler a named type to
// reason about.
type visibility string

const (
	visPublic         visibility = "PUBLIC"            // public C API from include/openssl/*.h
	visPrivate        visibility = "PRIVATE"           // internal C-linkage API
	visPrivateCxx     visibility = "PRIVATE_CXX"       // internal C++ function
	visPrivateCxxClas visibility = "PRIVATE_CXX_CLASS" // internal C++ class (all members)
	visPublicCxx      visibility = "PUBLIC_CXX"        // public C++ function
	visPublicCxxClass visibility = "PUBLIC_CXX_CLASS"  // public C++ class (all members)
)

// symbolInfo holds a symbol name and its visibility classification.
type symbolInfo struct {
	name       string
	visibility visibility
}

func main() {
	flag.Parse()

	if inFile == "" {
		fmt.Fprintf(os.Stderr, "Error: -in is required\n")
		flag.Usage()
		os.Exit(1)
	}
	if outFile == "" {
		fmt.Fprintf(os.Stderr, "Error: -out is required\n")
		flag.Usage()
		os.Exit(1)
	}
	if namespace != "" && !namespacePattern.MatchString(namespace) {
		fmt.Fprintf(os.Stderr, "Error: -namespace must match %s, got: %q\n",
			namespacePattern, namespace)
		os.Exit(1)
	}
	if privateVersion != "" && !privateVersionPattern.MatchString(privateVersion) {
		fmt.Fprintf(os.Stderr, "Error: -private-version must match %s, got: %q\n",
			privateVersionPattern, privateVersion)
		os.Exit(1)
	}

	versionSymbols, versions, err := readRegistry(inFile)
	if err != nil {
		fmt.Fprintf(os.Stderr, "Error reading registry %s: %v\n", inFile, err)
		os.Exit(1)
	}

	versionSymbols, versions, privateSymbols := splitPrivate(versionSymbols, versions)

	if namespace != "" {
		versionSymbols, versions, err = applyNamespace(versionSymbols, versions, namespace)
		if err != nil {
			fmt.Fprintf(os.Stderr, "Error applying namespace %q: %v\n", namespace, err)
			os.Exit(1)
		}
	}
	nodeNamespace := namespace
	if nodeNamespace == "" {
		nodeNamespace = defaultNamespace
	}
	privateNode := privateNodeName(nodeNamespace, privateVersion)

	if err := writeVersionScript(outFile, versions, versionSymbols, privateNode, privateSymbols); err != nil {
		fmt.Fprintf(os.Stderr, "Error writing version script: %v\n", err)
		os.Exit(1)
	}

	total := len(privateSymbols)
	for _, syms := range versionSymbols {
		total += len(syms)
	}
	nodes := len(versions)
	if len(privateSymbols) > 0 {
		nodes++
	}
	namespaceNote := ""
	if namespace != "" {
		namespaceNote = fmt.Sprintf(", namespace %s", namespace)
	}
	fmt.Fprintf(os.Stderr, "Generated %s (%d symbols across %d version(s)%s)\n",
		outFile, total, nodes, namespaceNote)
}

// isPrivate reports whether a visibility marks internal API.
func isPrivate(v visibility) bool {
	return v == visPrivate || v == visPrivateCxx || v == visPrivateCxxClas
}

// splitPrivate moves every PRIVATE* symbol out of the public nodes and returns
// them separately, sorted by name. A public node left with no symbols is
// dropped, so the result never declares an empty node.
func splitPrivate(versionSymbols map[string][]symbolInfo, versions []string) (map[string][]symbolInfo, []string, []symbolInfo) {
	publicSymbols := make(map[string][]symbolInfo, len(versionSymbols))
	publicVersions := make([]string, 0, len(versions))
	var privateSymbols []symbolInfo
	for _, version := range versions {
		var pub []symbolInfo
		for _, sym := range versionSymbols[version] {
			if isPrivate(sym.visibility) {
				privateSymbols = append(privateSymbols, sym)
			} else {
				pub = append(pub, sym)
			}
		}
		if len(pub) > 0 {
			publicSymbols[version] = pub
			publicVersions = append(publicVersions, version)
		}
	}
	sort.Slice(privateSymbols, func(a, b int) bool {
		return privateSymbols[a].name < privateSymbols[b].name
	})
	return publicSymbols, publicVersions, privateSymbols
}

// privateNodeName returns "<namespace>_PRIVATE", or
// "<namespace>_PRIVATE_<version>" when a version is given.
//
// _awslc_write_version_script() in cmake/GenerateVersionScript.cmake turns the
// placeholder into the versioned name textually; keep the two in step
// (tests/ci/run_symbol_version_test.sh diffs them).
func privateNodeName(namespace, version string) string {
	if version == "" {
		return namespace + privateNodeSuffix
	}
	return namespace + privateNodeSuffix + "_" + version
}

// applyNamespace rewrites the namespace of every version node, preserving the
// oldest-first ordering of versions. Its parameters and results mirror
// readRegistry's, so the two compose directly in main().
//
// _awslc_write_namespaced_version_script() in cmake/GenerateVersionScript.cmake
// implements the same rename textually, so a build can apply a namespace without
// a Go toolchain (-DDISABLE_GO=ON). The two must produce identical output;
// tests/ci/run_symbol_version_test.sh asserts that. Keep them in step.
func applyNamespace(versionSymbols map[string][]symbolInfo, versions []string, namespace string) (map[string][]symbolInfo, []string, error) {
	renamedVersions := make([]string, 0, len(versions))
	renamedSymbols := make(map[string][]symbolInfo, len(versionSymbols))
	for _, version := range versions {
		m := nodeNamePattern.FindStringSubmatch(version)
		if m == nil {
			return nil, nil, fmt.Errorf("version node %q is not of the form <namespace>_<major>.<minor>", version)
		}
		renamed := namespace + "_" + m[2]
		// Distinct nodes must not collapse onto one another; that would silently
		// drop a node's symbols.
		if _, exists := renamedSymbols[renamed]; exists {
			return nil, nil, fmt.Errorf("version node %q collides with another node after renaming to %q", version, renamed)
		}
		renamedVersions = append(renamedVersions, renamed)
		renamedSymbols[renamed] = versionSymbols[version]
	}
	return renamedSymbols, renamedVersions, nil
}

// readRegistry opens a symbol registry file and parses it.
func readRegistry(filename string) (map[string][]symbolInfo, []string, error) {
	f, err := os.Open(filename)
	if err != nil {
		return nil, nil, err
	}
	defer f.Close()
	return readRegistryFrom(f)
}

// readRegistryFrom parses the symbol registry from a reader and returns a map
// of version to its symbols, plus the versions sorted oldest-first.
// Each line is "<symbol> <version>" or "<symbol> <version> <visibility>".
func readRegistryFrom(r io.Reader) (map[string][]symbolInfo, []string, error) {
	versionSymbols := make(map[string][]symbolInfo)
	scanner := bufio.NewScanner(r)
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) < 2 || len(fields) > 3 {
			return nil, nil, fmt.Errorf("malformed line (expected 'symbol version [visibility]'): %q", line)
		}
		symbol, version := fields[0], fields[1]
		vis := visPublic
		if len(fields) == 3 {
			vis = visibility(fields[2])
		}
		versionSymbols[version] = append(versionSymbols[version], symbolInfo{
			name:       symbol,
			visibility: vis,
		})
	}
	if err := scanner.Err(); err != nil {
		return nil, nil, err
	}

	versions := make([]string, 0, len(versionSymbols))
	for v := range versionSymbols {
		versions = append(versions, v)
	}
	sort.Slice(versions, func(i, j int) bool {
		return versionLess(versions[i], versions[j])
	})

	return versionSymbols, versions, nil
}

// versionLess compares two version strings of the form "AWS_LC_X_Y".
func versionLess(a, b string) bool {
	ma, na := parseVersion(a)
	mb, nb := parseVersion(b)
	if ma != mb {
		return ma < mb
	}
	return na < nb
}

// parseVersion extracts (major, minor) from "AWS_LC_X.Y".
func parseVersion(v string) (int, int) {
	s := strings.TrimPrefix(v, "AWS_LC_")
	parts := strings.SplitN(s, ".", 2)
	if len(parts) != 2 {
		return 0, 0
	}
	major, _ := strconv.Atoi(parts[0])
	minor, _ := strconv.Atoi(parts[1])
	return major, minor
}

// writeVersionScript creates a file and writes the GNU ld version script to it.
func writeVersionScript(filename string, versions []string, versionSymbols map[string][]symbolInfo, privateNode string, privateSymbols []symbolInfo) error {
	f, err := os.Create(filename)
	if err != nil {
		return err
	}
	defer f.Close()
	return writeVersionScriptTo(f, versions, versionSymbols, privateNode, privateSymbols)
}

// writeVersionScriptTo emits the GNU ld version script to a writer: one node
// per public version, oldest first, then privateNode holding privateSymbols
// (omitted if there are none).
func writeVersionScriptTo(w io.Writer, versions []string, versionSymbols map[string][]symbolInfo, privateNode string, privateSymbols []symbolInfo) error {
	bw := bufio.NewWriter(w)

	fmt.Fprintf(bw, "# GNU ld version script for AWS-LC\n")
	fmt.Fprintf(bw, "# Auto-generated from symbol registry. Do not edit manually.\n")
	fmt.Fprintf(bw, "# To add new symbols: util/update_symbol_version.sh <new_version>\n")
	fmt.Fprintf(bw, "# To regenerate:      util/generate_initial_version_scripts.sh\n")
	// Fixed text, whatever the private node is called, so that CMake's textual
	// rename of the checked-in script matches -namespace/-private-version output.
	if len(privateSymbols) > 0 {
		fmt.Fprintf(bw, "#\n")
		fmt.Fprintf(bw, "# The last node holds internal symbols. The checked-in script names it with\n")
		fmt.Fprintf(bw, "# the placeholder AWS_LC_PRIVATE, which CMake renames to\n")
		fmt.Fprintf(bw, "# <namespace>_PRIVATE_<release version> when it applies the script.\n")
		fmt.Fprintf(bw, "# See docs/SymbolVersioning.md.\n")
	}

	nodes := append([]string(nil), versions...)
	if len(privateSymbols) > 0 {
		nodes = append(nodes, privateNode)
	}
	for i, node := range nodes {
		fmt.Fprintf(bw, "\n")
		syms := privateSymbols
		if i < len(versions) {
			syms = versionSymbols[node]
		}
		predecessor := ""
		if i > 0 {
			predecessor = nodes[i-1]
		}
		writeNode(bw, node, syms, predecessor)
	}

	return bw.Flush()
}

// writeNode emits one version node. C and PRIVATE symbols are emitted as plain
// symbol names. C++ symbols are emitted in an "extern C++" block with glob
// patterns that match the demangled name (function_name followed by parameter
// list). The base node (no predecessor) gets "local: *;" to hide everything
// unlisted; later nodes inherit that and name their predecessor instead.
func writeNode(bw *bufio.Writer, node string, symbols []symbolInfo, predecessor string) {
	syms := make([]symbolInfo, len(symbols))
	copy(syms, symbols)
	sort.Slice(syms, func(a, b int) bool {
		return syms[a].name < syms[b].name
	})

	// Separate C-linkage symbols from C++ function/class symbols.
	var cSymbols []string
	var cxxFuncSymbols []string
	var cxxClassSymbols []string
	for _, sym := range syms {
		switch sym.visibility {
		case visPrivateCxx, visPublicCxx:
			cxxFuncSymbols = append(cxxFuncSymbols, sym.name)
		case visPrivateCxxClas, visPublicCxxClass:
			cxxClassSymbols = append(cxxClassSymbols, sym.name)
		default:
			cSymbols = append(cSymbols, sym.name)
		}
	}

	fmt.Fprintf(bw, "%s {\n", node)
	fmt.Fprintf(bw, "  global:\n")
	for _, sym := range cSymbols {
		fmt.Fprintf(bw, "    %s;\n", sym)
	}
	if len(cxxFuncSymbols) > 0 || len(cxxClassSymbols) > 0 {
		fmt.Fprintf(bw, "    extern \"C++\" {\n")
		for _, sym := range cxxFuncSymbols {
			// Glob pattern matches the demangled name. The symbol name
			// already includes the namespace (e.g., "bssl::func_name")
			// if it was declared inside a namespace block.
			fmt.Fprintf(bw, "      %s*;\n", sym)
		}
		for _, sym := range cxxClassSymbols {
			// "ns::ClassName::*" matches all member functions.
			fmt.Fprintf(bw, "      %s::*;\n", sym)
		}
		fmt.Fprintf(bw, "    };\n")
	}

	if predecessor == "" {
		fmt.Fprintf(bw, "  local:\n")
		fmt.Fprintf(bw, "    *;\n")
		fmt.Fprintf(bw, "};\n")
	} else {
		fmt.Fprintf(bw, "} %s;\n", predecessor)
	}
}
