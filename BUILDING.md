# Building AWS-LC

## Build Prerequisites

The standalone CMake build is primarily intended for developers. If embedding
AWS-LC into another project with a pre-existing build system, see
[INCORPORATING.md](./INCORPORATING.md).

If in doubt, use the most recent stable version of each build tool.

  * [CMake](https://cmake.org/download/) 3.0 or later is required.

  * A recent version of Perl is required. On Windows,
    [Active State Perl](http://www.activestate.com/activeperl/) has been
    reported to work, as has MSYS Perl.
    [Strawberry Perl](http://strawberryperl.com/) also works but it adds GCC
    to `PATH`, which can confuse some build tools when identifying the compiler
    (removing `C:\Strawberry\c\bin` from `PATH` should resolve any problems).
    If Perl is not found by CMake, it may be configured explicitly by setting
    `PERL_EXECUTABLE`.
    * To build without Perl (not recommended) see [this section.](#using-pre-generated-build-files)

  * [Go](https://golang.org/dl/) 1.20 or later is required. If not found by
    CMake, the go executable may be configured explicitly by setting
    `GO_EXECUTABLE`.
    * To build without Go (not recommended) see [this section.](#using-pre-generated-build-files)

  * Building with [Ninja](https://ninja-build.org/) instead of Make is
    recommended, because it makes builds faster. On Windows, CMake's Visual
    Studio generator may also work, but it not tested regularly and requires
    recent versions of CMake for assembly support.

  * On Windows only, [NASM](https://www.nasm.us/) is required. If not found
    by CMake, it may be configured explicitly by setting
    `CMAKE_ASM_NASM_COMPILER`.

  * C and C++ compilers with C++11 support are required. On Windows, MSVC 14
    (Visual Studio 2015) or later with Platform SDK 8.1 or later are supported,
    but newer versions are recommended. We will drop support for Visual Studio
    2015 in March 2022, five years after the release of Visual Studio 2017.
    Recent versions of GCC (4.1.3+) and Clang should work on non-Windows
    platforms, and maybe on Windows too.

  * On x86_64 Linux, the tests have an optional
    [libunwind](https://www.nongnu.org/libunwind/) dependency to test the
    assembly more thoroughly.

## Building

We use CMake to manage the build process. Note that the executable name for
CMake version 3.0 and later differs depending on the OS. For example, on Amazon
Linux 2 the executable name is `cmake3` while on Ubuntu 20.04 the executable
name is `cmake`. Modify command snippets below accordingly.

Using Ninja (note the 'N' is capitalized in the cmake invocation):

    cmake -GNinja -B build
    ninja -C build

Using Make (does not work on Windows):

    cmake -B build
    make -C build

This produces a debug build by default. Optimisation isn't enabled, and debug
assertions are included. Pass `-DCMAKE_BUILD_TYPE=Release` to `cmake` to
configure a release build:

    cmake -GNinja -B build -DCMAKE_BUILD_TYPE=Release
    ninja -C build

If you want to cross-compile then there is an example toolchain file for 32-bit
Intel in `util/`. Wipe out the build directory, run `cmake` like this:

    cmake -B build -DCMAKE_TOOLCHAIN_FILE=../util/32-bit-toolchain.cmake -GNinja

If you want to build as a shared library, pass `-DBUILD_SHARED_LIBS=1`. On
Windows, where functions need to be tagged with `dllimport` when coming from a
shared library, define `BORINGSSL_SHARED_LIBRARY` in any code which `#include`s
the BoringSSL headers.

In order to serve environments where code-size is important as well as those
where performance is the overriding concern, `OPENSSL_SMALL` can be defined to
remove some code that is especially large.

### Distribution Packaging Mode

For system-wide installation on Linux and BSD systems, AWS-LC supports distribution
packaging mode. Enable it by passing `-DENABLE_DIST_PKG=1` to CMake:

```bash
cmake -GNinja -B build \
  -DBUILD_SHARED_LIBS=ON \
  -DENABLE_DIST_PKG=ON \
  -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_INSTALL_PREFIX=/usr/local
ninja -C build
sudo ninja -C build install
```

This mode enables:

- **SONAME versioning**: Shared libraries use standard SONAME (e.g., `libcrypto-awslc.so.1`)
- **Symbol versioning**: ELF symbol versioning for ABI stability tracking (e.g., `AWS_LC_1.0`)
- **Cohabitant headers**: Headers installed to `include/aws-lc/openssl/` to coexist with other
  crypto libraries without conflicts

Symbol versioning ensures backward compatibility and enables multiple AWS-LC versions to
coexist on the same system. It is on by default in this mode but is an independent
option, so it can also be enabled on its own:

```bash
cmake -GNinja -B build \
  -DBUILD_SHARED_LIBS=ON \
  -DENABLE_PRE_SONAME_BUILD=OFF \
  -DENABLE_SYMBOL_VERSIONING=ON \
  -DCMAKE_BUILD_TYPE=Release
```

That produces versioned symbols with a standard SONAME while leaving headers in
`include/openssl` and the `bssl` tool unrenamed. `-DENABLE_PRE_SONAME_BUILD=OFF`
is what provides the SONAME outside of distribution packaging mode; the
deprecation warning it prints is expected. `-DSYMBOL_VERSION_NAMESPACE=<prefix>`
replaces the `AWS_LC` node prefix, which is only appropriate for a privately
distributed libcrypto. See [docs/SymbolVersioning.md](docs/SymbolVersioning.md)
for detailed information about symbol versioning, version evolution, and CI
integration.

### System Crypto Policies (opt-in)

On Linux distributions that ship the `crypto-policies` framework (for example
Amazon Linux and Fedora), AWS-LC can be built to seed newly created `SSL_CTX`
objects from the system-wide policy file the framework renders for AWS-LC. This
is disabled by default; enable it with `-DENABLE_CRYPTO_POLICIES=ON`. It is aimed
at distribution packagers who want AWS-LC to honor the operator-selected system
TLS policy without per-application code changes.

When enabled, `SSL_CTX_new` reads
`/etc/crypto-policies/back-ends/aws-lc.config` after applying AWS-LC's
built-in defaults and applies the `CipherString`, `Ciphersuites`,
`TLS`/`DTLS` `MinProtocol`/`MaxProtocol`, `Groups`, and `SignatureAlgorithms`
directives. This is best-effort: a missing or malformed file, or a directive
AWS-LC does not support, is ignored, and consumers may still override any setting
afterward. The `@SECLEVEL=N` prefix in `CipherString` is parsed and dropped
because AWS-LC does not implement OpenSSL security levels.

A `crypto-policies` installation without an AWS-LC generator renders no such
file, and seeding on that host does nothing. Point
`AWSLC_CRYPTO_POLICY_FILE` at another back-end there, such as
`/etc/crypto-policies/back-ends/opensslcnf.config`, which carries the same
directives in OpenSSL's spellings.

`Groups` and `SignatureAlgorithms` are narrowed to the algorithms AWS-LC
implements before being applied, keeping the operator's preference order. A stock
policy value names algorithms AWS-LC does not have, such as X448 and the FFDHE
groups, and the corresponding setters reject a whole list on the first name they
do not recognize; without narrowing, the directive would have no effect at all.
The OpenSSL group-list modifiers are honored: `*` and `?` are stripped, since
AWS-LC selects its own key shares, and `-` drops the group. A removal is applied
to AWS-LC's default list. An empty group list will result in AWS-LC's default list
being used.

`SignatureAlgorithms` carries the same modifiers and is read the same way. AWS-LC
signs with a different default list than it accepts, so a removal there is applied
to each of them.

A `MinProtocol` naming a version AWS-LC does not have is the exception: the floor
rises to the policy's `MaxProtocol`. Ignoring the directive would leave AWS-LC's
built-in floor of TLS 1.0, which is below any floor the policy can ask for, so
the context would offer the versions the policy forbids. A `MinProtocol` older
than TLS 1.0, such as `SSLv3`, keeps the built-in floor, which is already
stricter.

AWS-LC's post-quantum algorithms survive a policy that says nothing about them.
Every policy the framework ships today predates ML-KEM and ML-DSA, and the
setters replace AWS-LC's defaults rather than intersect with them, so seeding
would otherwise downgrade every context. A policy that names any post-quantum
algorithm is taken at its word and nothing is added back.

To turn post-quantum off, put AWS-LC's own directive in a drop-in file:

```
# /etc/crypto-policies/local.d/aws-lc-no-pq.config
AWSLC.PostQuantum = off
```

Then run `update-crypto-policies`, which appends the drop-in to the generated
back-end file. Do not write the directive into that generated file yourself. The
framework rewrites it on every policy change and package update, which would
discard the directive.

The drop-in is only for going against the selected policy. A policy that
excludes post-quantum algorithms gets the directive from the AWS-LC generator
itself.

A hybrid group needs its classical half, so removing `secp384r1` also removes
`SecP384r1MLKEM1024`, whether the policy names the hybrid or not. An algorithm the
policy removes with `-` stays out, in either directive.

AWS-LC reads the file once per process, as OpenSSL reads `openssl.cnf`, so a
policy change takes effect only in processes started afterward. A read that fails
is retried on the next `SSL_CTX_new`, so a policy file that appears later is
picked up.

`AWSLC_CRYPTO_POLICY_FILE` names the policy file, at build time with
`-DAWSLC_CRYPTO_POLICY_FILE=/path/to/file` and at run time as an environment
variable, which wins. The environment is ignored in set-uid and set-gid
processes.

### Sized Deallocation with `sdallocx` (opt-in)

By default `OPENSSL_malloc` allocates with `malloc` and `OPENSSL_free` releases
with `free`. Some allocators, such as jemalloc, also provide `sdallocx`, a
variant of `free` that is told the size of the allocation and can save work. To
make `OPENSSL_free` release with `sdallocx` when it is available, define
`BORINGSSL_DETECT_SDALLOCX` when compiling AWS-LC, for example:

    cmake -GNinja -B build -DCMAKE_C_FLAGS="-DBORINGSSL_DETECT_SDALLOCX"

The definition must be in effect when AWS-LC itself is compiled. Defining it
only when compiling an application that uses AWS-LC has no effect. It only
takes effect on ELF platforms such as Linux, and never in ASan builds or when
the allocation functions are replaced with `CRYPTO_set_mem_functions` or the
`OPENSSL_memory_*` symbols.

AWS-LC then refers to `sdallocx` as a weak symbol and releases with `free` if
the symbol is missing. The symbol binds to whatever `sdallocx` is visible when
AWS-LC is linked or loaded. That may be one in a shared library that is
preloaded, or that another library in the process depends on, and nothing ties
it to the `malloc` in use. If you opt in, you must ensure that `malloc` and
`sdallocx` are provided by the same allocator in every process that uses the
resulting build of AWS-LC. Otherwise `OPENSSL_free` passes memory to an
allocator that did not allocate it, which corrupts the heap or crashes the
process, in a FIPS build as early as the power-on self-tests.

### Other Build Options

See [CMake's documentation](https://cmake.org/cmake/help/v3.4/manual/cmake-variables.7.html)
for other variables which may be used to configure the build.

You usually don't need to run `cmake` again after changing `CMakeLists.txt`
files because the build scripts will detect changes to them and rebuild
themselves automatically.

### Building for Android

It's possible to build BoringSSL with the Android NDK using CMake. Recent
versions of the NDK include a CMake toolchain file which works with CMake 3.6.0
or later. This has been tested with version r16b of the NDK.

Unpack the Android NDK somewhere and export `ANDROID_NDK` to point to the
directory. Then run CMake like this:

    cmake -DANDROID_ABI=armeabi-v7a \
          -DANDROID_PLATFORM=android-19 \
          -DCMAKE_TOOLCHAIN_FILE=${ANDROID_NDK}/build/cmake/android.toolchain.cmake \
          -GNinja -B build

Once you've run that, Ninja should produce Android-compatible binaries.  You
can replace `armeabi-v7a` in the above with `arm64-v8a` and use API level 21 or
higher to build aarch64 binaries.

For other options, see the documentation in the toolchain file.

To debug the resulting binaries on an Android device with `gdb`, run the
commands below. Replace `ARCH` with the architecture of the target device, e.g.
`arm` or `arm64`.

    adb push ${ANDROID_NDK}/prebuilt/android-ARCH/gdbserver/gdbserver \
        /data/local/tmp
    adb forward tcp:5039 tcp:5039
    adb shell /data/local/tmp/gdbserver :5039 /path/on/device/to/binary

Then run the following in a separate shell. Replace `HOST` with the OS and
architecture of the host machine, e.g. `linux-x86_64`.

    ${ANDROID_NDK}/prebuilt/HOST/bin/gdb
    target remote :5039  # in gdb

### Building for iOS

To build for iOS, pass `-DCMAKE_OSX_SYSROOT=iphoneos` and
`-DCMAKE_OSX_ARCHITECTURES=ARCH` to CMake, where `ARCH` is the desired
architecture, matching values used in the `-arch` flag in Apple's toolchain.

Passing multiple architectures for a multiple-architecture build is not
supported.

### Building with Prefixed Symbols

BoringSSL's build system has experimental support for adding a custom prefix to
all symbols. This can be useful when linking multiple versions of BoringSSL in
the same project to avoid symbol conflicts.

In order to build with prefixed symbols, the `BORINGSSL_PREFIX` CMake variable
should specify the prefix to add to all symbols, and the
`BORINGSSL_PREFIX_SYMBOLS` CMake variable should specify the path to a file
which contains a list of symbols which should be prefixed (one per line;
comments are supported with `#`). In other words, `cmake -B build
-DBORINGSSL_PREFIX=MY_CUSTOM_PREFIX
-DBORINGSSL_PREFIX_SYMBOLS=/path/to/symbols.txt` will configure the build to add
the prefix `MY_CUSTOM_PREFIX` to all of the symbols listed in
`/path/to/symbols.txt`.

It is currently the caller's responsibility to create and maintain the list of
symbols to be prefixed. Alternatively, `util/read_symbols.go` reads the list of
exported symbols from a `.a` file, and can be used in a build script to generate
the symbol list on the fly (by building without prefixing, using
`read_symbols.go` to construct a symbol list, and then building again with
prefixing).

Prefixing cannot be combined with symbol versioning (the version scripts
reference the unprefixed names); configuring both is rejected. To distinguish
libraries that must keep identical symbol names, use a symbol version
namespace instead (see [docs/SymbolVersioning.md](docs/SymbolVersioning.md)).

This mechanism is under development and may change over time. Please contact the
BoringSSL maintainers if making use of it.

## Known Limitations on Windows

  * CMake can generate Visual Studio projects, but the generated project files
    don't have steps for assembling the assembly language source files, so they
    currently cannot be used to build BoringSSL.

## ARM CPU Capabilities

ARM, unlike Intel, does not have a userspace instruction that allows
applications to discover the capabilities of the processor. Instead, the
capability information has to be provided by a combination of compile-time
information and the operating system.

BoringSSL determines capabilities at compile-time based on `__ARM_NEON`,
`__ARM_FEATURE_AES`, and other preprocessor symbols defined in
[Arm C Language Extensions (ACLE)](https://developer.arm.com/architectures/system-architectures/software-standards/acle).
These values are usually controlled by the `-march` flag. You can also define
any of the following to enable the corresponding ARM feature, but using the ACLE
symbols via `-march` is recommended.

  * `OPENSSL_STATIC_ARMCAP_NEON`
  * `OPENSSL_STATIC_ARMCAP_AES`
  * `OPENSSL_STATIC_ARMCAP_SHA1`
  * `OPENSSL_STATIC_ARMCAP_SHA256`
  * `OPENSSL_STATIC_ARMCAP_PMULL`

The resulting binary will assume all such features are always present. This can
reduce code size, by allowing the compiler to omit fallbacks. However, if the
feature is not actually supported at runtime, BoringSSL will likely crash.

BoringSSL will additionally query the operating system at runtime for additional
features, e.g. with `getauxval` on Linux. This allows a single binary to use
newer instructions when present, but still function on CPUs without them. But
some environments don't support runtime queries. If building for those, define
`OPENSSL_STATIC_ARMCAP` to limit BoringSSL to compile-time capabilities. If not
defined, the target operating system must be known to BoringSSL.

## Binary Size

The implementations of some algorithms require a trade-off between binary size
and performance. For instance, BoringSSL's fastest P-256 implementation uses a
148 KiB pre-computed table. To optimize instead for binary size, pass
`-DOPENSSL_SMALL=1` to CMake or define the `OPENSSL_SMALL` preprocessor symbol.

On x86_64, `OPENSSL_SMALL` excludes the AVX-512 assembly implementations (it
implies `MY_ASSEMBLER_IS_TOO_OLD_FOR_512AVX`) but keeps the ADX/AVX2 fast
paths for X25519, Ed25519, RSA, and DH, which cost roughly 370 KiB. Consumers
who want the absolute minimum size and are willing to accept portable C
fallbacks for those algorithms can additionally pass
`-DMY_ASSEMBLER_IS_TOO_OLD_FOR_ADX_AVX2=1` to exclude that assembly as well.

### Discarding unused code when linking statically

Non-FIPS GCC and Clang builds use `-ffunction-sections -fdata-sections` by
default, except when Clang uses the MSVC-compatible clang-cl driver. Static
consumers can discard unused code at link time:

    cc main.c libcrypto.a -Wl,--gc-sections     # GNU ld, LLD
    cc main.c libcrypto.a -Wl,-dead_strip       # Apple ld64

Linker garbage collection can more than halve the resulting binary. The extra
section headers make `libcrypto.a` larger, so measure the linked binary rather
than the archive. Pass `-DENABLE_FUNCTION_SECTIONS=0` to disable these flags.

Some APIs retain large lookup tables. `EVP_parse_public_key` and
`X509_get_pubkey` retain the method table for every supported key type,
including ML-KEM and ML-DSA. `EVP_get_cipherbyname`, `EVP_get_digestbyname`,
`OBJ_nid2sn`, and `ERR_reason_error_string` retain their respective lookup
tables. Prefer direct accessors such as `EVP_aes_256_gcm()` when possible.

## Excluding x86 and x86_64 assembly by instruction set

The exclusion options form an implication hierarchy:
`MY_ASSEMBLER_IS_TOO_OLD_FOR_AVX` implies
`MY_ASSEMBLER_IS_TOO_OLD_FOR_ADX_AVX2`, which implies
`MY_ASSEMBLER_IS_TOO_OLD_FOR_512AVX`. `OPENSSL_SMALL` enables only the AVX-512
option on x86_64.

| Option | Excludes |
|---|---|
| `MY_ASSEMBLER_IS_TOO_OLD_FOR_512AVX` | AVX-512 |
| `MY_ASSEMBLER_IS_TOO_OLD_FOR_ADX_AVX2` | ADX and AVX2 code in the same sources, but not all AVX2 or BMI1/BMI2 |
| `MY_ASSEMBLER_IS_TOO_OLD_FOR_AVX` | AVX and AVX2, plus the preceding tiers; also applies to 32-bit x86 |

All three options have guards in the pre-generated assembly under
`generated-src/`, so they take effect with or without Perl.

# Running Tests

There are two sets of tests: the C/C++ tests and the blackbox tests. For former
are built by Ninja and can be run from the top-level directory with `go run
util/all_tests.go`. The latter have to be run separately by running `go test`
from within `ssl/test/runner`.

Both sets of tests may also be run with `ninja -C build run_tests`, but CMake
3.2 or later is required to avoid Ninja's output buffering.

# Using Pre-Generated Build Files

If your project is unable to take on a Go or Perl dependency, the AWS-LC repository
provides generated build files. These can be used in place of the files that would
normally be generated by these dependencies.

It is still recommended to have both Go and Perl installed to be able to run the full
range of unit tests, as well as running valgrind and SDE tests. Building without Go now
produces a new target, `run_minimal_tests` in place of `run_tests`.

More information on this can be found in [INCORPORATING.md](/INCORPORATING.md).

# VM UBE Detection

A VMM can snapshot, clone, and restore VMs. AWS-LC supports VM UBE-type
uniqueness breaking event detection on Linux. This mechanism is used for
security hardening. Two backends are supported:

- **vmclock** (preferred) via `/dev/vmclock0`, following the
  [vmclock specification](https://uapi-group.org/specifications/specs/vmclock/).
- **SysGenID** (fallback) via `/dev/sysgenid`
  (https://lkml.org/lkml/2021/3/8/677).

At initialization AWS-LC prefers vmclock: if `/dev/vmclock0` is present and
usable it is used, otherwise AWS-LC falls back to `/dev/sysgenid`. If neither
interface is found, the mechanism is ignored.

## VM UBE Prerequisites

VM snapshots taken on active hosts can potentially be unsafe to use.
See "Snapshot Safety Prerequisites" here: https://lkml.org/lkml/2021/3/8/677

The process must be able to open and map the selected device read-only.
Configure device permissions accordingly, and for containers the corresponding
device access rules. A root-only `/dev/vmclock0` is not usable by an
unprivileged process; AWS-LC will try SysGenID instead.

## VM Clones and the Guest Kernel RNG

VM UBE detection triggers DRBG reseeds. It does not affect which entropy source
is used.

The vmclock counter can change before the guest kernel has reseeded its RNG. In
that window, clones that reseed only from the operating system can reach the same
DRBG state and produce matching output until their next reseed. This affects
builds with `DISABLE_CPU_JITTER_ENTROPY=ON` (the default for non-FIPS builds) on
CPUs without RDRAND or RNDR. On CPUs that support either instruction, AWS-LC
also mixes its output into every randomness request.

To add an entropy source that is independent of the kernel RNG on such hosts,
build with `-DDISABLE_CPU_JITTER_ENTROPY=OFF`.

## Testing VM UBE Detection

The device nodes are not generally available in build/test environments, so
each backend can be pointed at a regular file that stands in for its device
node:

- `-DTEST_SYSGENID_PATH=<file>` exercises the SysGenID backend.
- `-DTEST_VMCLOCK_PATH=<file>` exercises the vmclock backend.

Setting either option enables VM UBE test mode. Because vmclock is preferred at
runtime, enabling both in a single build only exercises vmclock; to exercise the
SysGenID path (including the vmclock-to-SysGenID fallback), build with
`-DTEST_SYSGENID_PATH` alone. The CI scripts under `tests/ci/` build each backend
in a separate configuration for this reason.

Note this covers the fallback when vmclock is *absent*, not the rejection of a
present-but-invalid or inaccessible vmclock while a valid SysGenID is available;
that two-backend case is not currently exercised.

# FIPS Mode

For more details on building AWS-LC in FIPS mode, see the [crypto/fipsmodule/FIPS.md](crypto/fipsmodule/FIPS.md).

# Data Independent Timing on AArch64

The functions described in this section are still experimental.

The Data Independent Timing (DIT) flag on Arm64 processors, when
enabled, ensures the following as per [Arm A-profile Architecture
Registers
Document](https://developer.arm.com/documentation/ddi0601/2023-12/AArch64-Registers/DIT--Data-Independent-Timing):
- The timing of every load and store instruction is insensitive to the
  value of the data being loaded or stored.
- For certain data processing instructions, the instruction takes a
  time which is independent of the data in the registers and the NZCV
  flags.

It is also expected to disable the Data Memory-dependent Prefetcher
(DMP) feature of Apple M-series CPUs starting at M3 as per [this
article](https://appleinsider.com/articles/24/03/21/apple-silicon-vulnerability-leaks-encryption-keys-and-cant-be-patched-easily).

Building with the option `-DENABLE_DATA_INDEPENDENT_TIMING=ON`
will enable the macro `SET_DIT_AUTO_RESET`. This macro is present at
the entry of functions that process/load/store secret data to set the
DIT flag and then restore it to its original value on entry.  With this
build option, there is an effect on performance that varies by
function and by processor architecture. The effect is mostly due to
setting and resetting the DIT flag. If it remains set over many calls,
the effect can be largely mitigated.

The macro and the functions invoked by it are internally declared,
being experimental. In the following, we tested the effect of
inserting the macro in the caller's application at the beginning of
the code scope that makes repeated calls to AWS-LC cryptographic
functions. The functions that are invoked in the macro,
`armv8_set_dit` and `armv8_restore_dit`, are placed at the beginning
and the end, respectively, of the benchmarking function `Speed()` in
`tool/speed.cc` when the `-dit` option is used.

    ./tool/bssl speed -dit

This resulted in benchmarks that are close to the release build
without the `-DENABLE_DATA_INDEPENDENT_TIMING=ON` flag when tested on
Apple M2.

The DIT capability, which is checked in `OPENSSL_cpuid_setup` can be
masked out at runtime by calling `armv8_disable_dit`. This would
result in having the functions `armv8_set_dit` and `armv8_restore_dit`
being of no effect. It can be made available again at runtime by calling
`armv8_enable_dit`.

**Important**: This runtime control is provided to users that would use
the build flag `ENABLE_DATA_INDEPENDENT_TIMING`, but would
then disable DIT capability at runtime. This is ideally done in
an initialization routine of AWS-LC before any threads are spawn.
Otherwise, there may be data races created because these functions write
to the global variable `OPENSSL_armcap_P`.
