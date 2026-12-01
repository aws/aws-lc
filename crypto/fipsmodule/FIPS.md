# FIPS 140-3

A submodule of AWS-LC, referred to here as the “FIPS module”, is periodically submitted for FIPS validation from the National Institute for Standards and Technology (NIST). This document contains notes about the design of our FIPS module and documentation on performing certain FIPS-related tasks. This document is not a substitute for reading the latest official FIPS Security Policies for the [dynamic module](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp5595.pdf) and [static module](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp5596.pdf). Please note that we cannot answer questions about FIPS, nor about using AWS-LC in a FIPS-compliant manner. Please consult with an [accredited CMVP lab](http://csrc.nist.gov/groups/STM/testing_labs/) or a compliance specialist on these topics.

## Validations

NIST has awarded the FIPS module of AWS-LC the following validation certificates as a Federal Information Processing Standards (FIPS) 140-3, level 1, cryptographic module.

* AWS-LC-FIPS v1.0: certificate [#4631](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/4631) - [security policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp4631.pdf)
* AWS-LC Cryptographic Module (dynamic library, NetOS): certificate [#5146](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5146) - [security policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp5146.pdf)
* AWS-LC-FIPS v2.0 (dynamic library): certificate [#5429](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5429) - [security policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp5429.pdf)
* AWS-LC-FIPS v2.0 (static library): certificate [#4816](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/4816) - [security policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp4816.pdf)
* AWS-LC-FIPS v3.1 (dynamic library): certificate [#5298](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5298) - [security policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp5298.pdf)
* AWS-LC-FIPS v3.1 (static library): certificate [#5314](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5314) - [security policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp5314.pdf)
* AWS-LC-FIPS v4.0 (dynamic library): certificate [#5595](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5595) - [security policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp5595.pdf)
* AWS-LC-FIPS v4.0 (static library): certificate [#5596](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5596) - [security policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp5596.pdf)

NIST has also awarded SP 800-90B validation certificates for our CPU Jitter Entropy Source.

1. 2023-09-14: entropy certificate [#E77](https://csrc.nist.gov/projects/cryptographic-module-validation-program/entropy-validations/certificate/77), [public use document](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/entropy/E77_PublicUse.pdf) - CPU Jitter RNG 3.4.0
1. 2025-08-25: entropy certificate [#E280](https://csrc.nist.gov/projects/cryptographic-module-validation-program/entropy-validations/certificate/280), [public use document](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/entropy/E280_PublicUse.pdf) - CPU Jitter RNG 3.6.3

## FIPS version number

The `FIPS_version` API, declared in `openssl/crypto.h`, returns the FIPS version number of the current build:

```c
OPENSSL_EXPORT uint32_t FIPS_version(void);
```

It returns 0 when AWS-LC is not built in FIPS mode. The FIPS version number is independent of the AWS-LC version number and is incremented each time a new FIPS branch is cut from mainline.

## Module name

The `FIPS_module_name` API, declared in `openssl/crypto.h`, returns the name of the cryptographic module:

```c
OPENSSL_EXPORT const char *FIPS_module_name(void);
```

It returns `AWS-LC FIPS` in FIPS builds and `AWS-LC` otherwise. Together with `FIPS_version`, it identifies the module, for example `AWS-LC FIPS module 5`, which is what `openssl version -fips` prints:

```
$ openssl version -fips
OpenSSL 1.1.1 (compatible; AWS-LC 5.7.0)
FIPS: enabled
FIPS module: AWS-LC FIPS module 5
```

## Platform Limitations

When building AWS-LC in FIPS mode, please be aware of the following platform limitations:

- Static FIPS builds are only supported on Linux platforms
- Shared library FIPS builds are supported on both Linux and Windows
- Windows Debug builds are not supported with FIPS

### Modules in Process

The modules below have been tested by an accredited lab and have been submitted to NIST for FIPS 140-3 validation.
* AWS-LC 5 Cryptographic Module (dynamic): [Review](https://csrc.nist.gov/Projects/Cryptographic-Module-Validation-Program/Modules-In-Process/Modules-In-Process-List)
* AWS-LC 5 Cryptographic Module (static): [Review](https://csrc.nist.gov/Projects/Cryptographic-Module-Validation-Program/Modules-In-Process/Modules-In-Process-List)

## Randomness generation design AWS-LC-FIPS v4.0

FIPS 140-3 requires the use of Deterministic Random Bit Generators (DRBGs, also called Pseudo-Random Number Generators, PRNGs). In AWS-LC, we use CTR-DRBGs instantiated with AES-256 exclusively. The public interfaces, declared in `rand.h`, produces its output using a CTR-DRBG. The AWS-LC randomness generation implementation is the same no matter whether you build the FIPS module or not.

The AWS-LC randomness generation system is an implementation of a SP800-90C tree-DRBG. The construction is illustrated below. The "front-end" per-thread CTR-DRBGs generates the random bytes output from the public interface functions e.g. `RAND_bytes`. The front-end CTR-DRBGs are seeded from per-thread "tree-DRBG" CTR-DRBGs by calling their "generate" function. The tree-DRBG per-thread CTR-DRBGs are generated for a global tree-DRBG CTR-DRBG which itself is seeded by a SP800-90B validated Jitter Entropy version.

```
          entropy_source
            interface
                |
    rand.c      |   tree_drbg_jitter_entropy.c
                |
  front-end     |   tree-DRBG
  per-thread    |   per-thread
 +-----------+  |  +-----------+
 | CTR-DRBG  | --> | CTR-DRBG  | -|
 +-----------+  |  +-----------+   -|
 +-----------+  |  +-----------+     --|     per-process         per-process
 | CTR-DRBG  | --> | CTR-DRBG  | ---|   --> +-----------+     +---------------+
 +-----------+  |  +-----------+     -----> | CTR-DRBG  | --> |Jitter Entropy |
      ...       |      ...              --> +-----------+     +---------------+
 +-----------+  |  +-----------+  -----|
 | CTR-DRBG  | --> | CTR-DRBG  |-|
 +-----------+  |  +-----------+
                |
```

In addition to being seeded by the tree-DRBGs, the front-end CTR-DRBGs also always use "additional input"/"Personalization String" when being seeded. The entropy is sourced from the operating system which are not FIPS-validated.

Finally, on some platforms, entropy is sourced from the CPU entropy source and added as additional input on each front-end CTR-DRBG generate call. This is sometimes referred to as "Prediction Resistance".

### Zeroization

FIPS requires that CTR-DRBG state be zeroed when the process exits. In order to implement this, all front-end per-thread CTR-DRBGs states are tracked in a linked list. On exit, a destructor function clears them. In order for this to be safe in the presence of threads, a lock is used to stop all other threads from using the CTR-DRBG states once this process has begun. Thus the main thread exiting may cause other threads to deadlock, and drawing on entropy in a destructor function may also deadlock.

CTR-DRBGs in the tree-DRBG are also zeroed. Technically, this is done by overwriting the CTR-DRBG states with random data per ISO/IEC 19790-2012 7.9.7.

### Entropy source configuration

Seed source: Jitter Entropy

Addition input / personalization string source: Operating system configured as follows

| Operating System | Function |
|-------------------|-----------|
| Linux (Amazon Linux, Ubuntu, Fedora, CentOS, etc) | getrandom, /dev/urandom |
| macOS | getentropy |
| iOS | CCRandomGenerateBytes |
| Android | getrandom, /dev/urandom |
| Windows | BCryptGenRandom, ProcessPrng |
| OpenBSD | getentropy |
| FreeBSD | getentropy |
| Generic | /dev/urandom |

Prediction resistance source: `rdrand` (x86_64) and `rndr` (Arm64)

## Breaking known-answer and continuous tests

Each known-answer test (KAT) uses a unique, random input value. `util/fipstools/break-kat.go` contains a listing of those values and can be used to corrupt a given test in a binary. Since changes to the KAT input values will invalidate the integrity test, `BORINGSSL_FIPS_BREAK_TESTS` can be defined using CMake CMAKE_C_FLAGS to disable it for the purposes of testing.

Some FIPS tests cannot be broken by replacing a known string in the binary. For those, when `BORINGSSL_FIPS_BREAK_TESTS` is defined, the environment variable `BORINGSSL_FIPS_BREAK_TEST` can be set to one of a number of values in order to break the corresponding test:

1. `RSA_PWCT`
2. `EC_PWCT`
3. `EDDSA_PWCT`
4. `MLKEM_PWCT`
5. `MLDSA_PWCT`

## Running ACVP tests

See `util/fipstools/acvp/ACVP.md` for details of how ACVP testing is done.

## Service Indicator

[FIPS 140-3 Implementation Guidance](https://csrc.nist.gov/Projects/cryptographic-module-validation-program/fips-140-3-ig-announcements),
Sec 2.4.C provides guidance on an Approved Security Service Indicator.
This indicator is used to inform the operator they are utilizing an approved cryptographic algorithm, security
function, or process in an approved manner.  In AWS-LC, we implemented a service indicator, that should be
checked at runtime, to indicate whether an API is used in an approved way with approved parameters.
This approach allows AWS-LC to offer both approved and non-approved algorithms.
Other cryptographic libraries may satisfy this requirement by returning an error code
or generally disabling all non-approved algorithm.

The service indicator is a  per-thread global struct which contains a counter and a lock.
When an approved service is called in an approved manner with approved parameters, the counter is incremented.
When the counter should be prevented from changing, the lock is set. In order to determine whether
a invoked service is approved, the user would retrieve the current value of the counter,
call an API, then check if the new counter value is not equal to the previous value.

The following code snippet from `service_indicator.h` shows the macro which performs the sequence of calls mentioned above.

```c++
#define CALL_SERVICE_AND_CHECK_APPROVED(approved, func)             \
  do {                                                              \
    (approved) = AWSLC_NOT_APPROVED;                                \
    int before = FIPS_service_indicator_before_call();              \
    func;                                                           \
    int after = FIPS_service_indicator_after_call();                \
    if (before != after) {                                          \
        assert(before + 1 == after);                                \
        (approved) = AWSLC_APPROVED;                                \
    }                                                               \
 }                                                                  \
 while(0)
```
Please review the correct [FIPS Security Policy](https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp4631.pdf)
to determine which APIs, algorithms, and parameters are approved.

## Integrity Test

FIPS-140 mandates that a module calculate an HMAC of its own code in a constructor function and compare the result to a known-good value. Typical code produced by a C compiler includes large numbers of relocations: places in the machine code where the linker needs to resolve and inject the final value of a symbolic expression. These relocations mean that the bytes that make up any specific bit of code generally aren't known until the final link has completed. Additionally, because of shared libraries and [ASLR](https://en.wikipedia.org/wiki/Address_space_layout_randomization), some relocations can only be resolved at run-time, and thus targets of those relocations vary even after the final link.

AWS-LC is linked (often statically) into a large number of binaries. It would be a significant cost if each of these binaries had to be post-processed in order to calculate the known-good HMAC value. We would much prefer if the value could be calculated, once, when AWS-LC itself is compiled. In order for the value to be calculated before the final link, there can be no relocations in the hashed code and data. 

We describe below how we build C and assembly code in order to produce a binary file containing the code and data for the FIPS module without that code having any relocations. There are two build configurations supported: **static** and **shared**. The shared build produces `libcrypto.so`, which includes the FIPS module and is significantly more straightforward and so is described first.

### Linux Shared build

First, all the C source files for the module are compiled as a single unit by compiling a single source file that `#include`s them all (this is [`bcm.c`](https://github.com/aws/aws-lc/blob/main/crypto/fipsmodule/bcm.c)). This, along with some assembly sources, comprise the FIPS module.

The object files resulting from compiling/assembling those files are linked in partial-linking mode with a [linker script](https://github.com/aws/aws-lc/blob/main/crypto/fipsmodule/gcc_fips_shared.lds) that causes the linker to insert symbols marking the beginning and end of the text and rodata sections. The linker script also discards other types of data sections to ensure that no unhashed data is used by the module.

One source of unhashable data is `rel.ro` sections, which contain data that includes function pointers. Since these function pointers are absolute, they are written by the dynamic linker at run-time and so must be eliminated. The pattern that causes them is when we have a static `EVP_MD` or `EVP_CIPHER` object thus, inside the module, this pattern is changed to instead reserve space in the [BSS](https://en.wikipedia.org/wiki/.bss) for the object, and to add a `CRYPTO_once_t` to protect its initialization.

Once the partially-linked result is linked again with other parts of libcrypto, to produce `libcrypto.so`, the contents of the module are fixed, as required. The module code uses the linker-added symbols to find its code and data at run-time and hashes them upon initialization. The result is compared against a value stored inside `libcrypto.so`, but outside of the module. That value will, initially, be incorrect, but `inject-hash.go` injects the correct value.

### Windows Shared build

The Shared Windows FIPS integrity test differs in two key ways:

1. How the start and end of the module are marked
2. How the correct integrity hash is calculated

Microsoft Visual C compiler (MSVC) does not support linker scripts that add symbols to mark the start and end of the text and rodata sections, as is done on Linux. Instead, `fips_shared_library_marker.c` is compiled twice to generate two object files that contain start/end functions and variables. MSVC `pragma` segment definitions are used to place the markers in specific sections (e.g. `.fipstx$a`). This particular name format uses [Portable Executable Grouped Sections](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format#grouped-sections-object-only) to control what section the code is placed in and the order within the section. With the start and end markers placed at `$a` and `$z` respectively, BCM puts everything in the `$b` section. When the final crypto.dll is built, all the code is in the `.fipstx` section, all data is in `.fipsda`, all constants are in `.fipsco`, all uninitialized items in `.fipsbs`, and everything is in the correct order.
The process to generate the expected integrity fingerprint follows the same approach as Linux and Apple, using `inject_hash.go` to patch the hash directly into the final binary:

1. Build `crypto.dll` from `bcm.c`, the start/end marker objects, and the rest of `fipsmodule`, using the `/MAP:` linker flag to produce a linker map file
2. `inject_hash.go -windows` parses the linker map file and the PE to locate the FIPS module boundaries via the marker symbols, computes the integrity hash over the module text and rodata, and patches the correct value directly into `crypto.dll`

### Linux Static build

The static build cannot depend on the shared-object linkage to resolve relocations and thus must take another path: the integrity hash is computed when `bcm.o` is built, long before it is linked into any binary. Every relocation inside the hashed region must therefore be *link-independent*: it must resolve to a location inside `bcm.o`'s single `.text` section, at a distance that is the same in every final link.

The static module is built without rewriting the compiler's output (there is no "delocator"). The steps are in `crypto/fipsmodule/CMakeLists.txt` under `FIPS_STATIC`:

1. `bcm.c` and the module's assembly are compiled normally into `bcm_library`, with `-fPIC`, `AWSLC_FIPS_STATIC_MODULE` and the force-included `awslc_bcm_visibility.h`. That header applies hidden visibility to every declaration, including undefined ones, and `OPENSSL_EXPORT` is `protected` inside the module. Neither can be preempted, so the compiler emits PC-relative references and never uses the GOT. Public symbols remain exported from any shared object `libcrypto.a` is linked into.
2. `util/fipstools/bcm_static_symbols -redirect` reads the ELF symbol and relocation tables of `bcm_library`. For every symbol the hashed code references but the module does not define, it generates a *redirector* stub, `AWSLC_bcm_redirector_<symbol>`, and an `objcopy --redefine-syms` list pointing the module at it. It fails the build if the hashed code references data outside of the module, uses the GOT, or contains absolute or TLS relocations, since those cannot be redirected.
3. `objcopy --redefine-syms` applies the renames.
4. `ld -r -T fips_static.lds` partially links the module and the stubs into one `.text` section: first `.text.awslc_bcm_support` (unhashed: the stubs and the other code that holds link-dependent references), then `BORINGSSL_bcm_text_start`, all code and read-only data, `BORINGSSL_bcm_text_end`, and the expected hash. `.data` and `.data.rel.ro` are discarded so that any slip-up fails the link.
5. `bcm_static_symbols -verify` checks that every relocation between the two markers targets the module's own `.text` section.
6. Because `ld -r` leaves even link-independent relocations unevaluated, the module is linked into a throwaway shared object, `bcm_relocated.so`, in which the linker evaluates them.
7. `inject_hash -in-object bcm_hashunset.o -in-hash bcm_relocated.so` hashes the module as it appears in `bcm_relocated.so` and patches the value into the object, producing `bcm.o`.

#### Redirector functions

The most obvious cause of relocations are out-calls from the module to non-cryptographic functions outside of the module. Most obviously these include `malloc`, `memcpy` and other libc functions, but also include calls to support code in AWS-LC such as functions for managing the error queue.

Offsets to these functions cannot be known until the final link because only the linker sees the object files containing them. Thus calls to these functions, and any references to their addresses, are renamed to a *redirector* function. The redirector functions contain a single jump instruction to the real function (preceded by `endbr64` or `bti c`, since a redirector's address may be taken) and are placed outside of the hashed region, but inside `bcm.o`'s `.text` section, so that the distance from the module to them is fixed.
In this diagram, the integrity check hashes from `module_start` to `module_end`. Since this does not cover the jump to `memcpy`, it's fine that the linker will poke the final offset into that instruction.

![module structure](./intcheck1.png)

#### Read-only data

Normally read-only data is placed in an `.rodata` segment that doesn't get mapped into memory with execute permissions. However, the offset of the data segment from the text segment is another thing that isn't determined until the final link. In order to fix data offsets before the link, the linker script places read-only data in the module's `.text` section. This might make building ROP chains easier for an attacker, but so it goes.

Data containing function pointers remains an issue, because it requires absolute relocations. The source-code changes described above for the shared build apply here too (`DEFINE_METHOD_FUNCTION` and friends in `delocate.h`).

#### Read-write data

Mutable data is a problem. It cannot be in the text segment because the text segment is mapped read-only. If it's in a different segment then the code cannot reference it with a known, IP-relative offset because the segment layout is only fixed during the final link. Mutable data is therefore always reached through a function:

1. `DEFINE_BSS_GET` declares an accessor, `<name>_bss_get`, that the module calls but that is never defined, so the compiler cannot inline it. The accessor's body is defined as `<name>_bss_get_impl` in `.text.awslc_bcm_support`, and `bcm_static_symbols` connects the two with a redirector.
2. Data that lives outside of the module, such as the CPU capability vectors, `stderr` and the `EVP_PKEY_ASN1_METHOD` tables defined in `crypto/evp_extra`, is reached through accessor functions defined outside of the module (for example `AWSLC_ia32cap_P_addr` and `AWSLC_get_stderr`).
3. The x86-64 assembly loads the address of `OPENSSL_ia32cap_P` with the `AWSLC_LEAQ_OPENSSL_IA32CAP_P` macro from `asm_base.h`, which `x86_64-xlate.pl` emits in place of `leaq OPENSSL_ia32cap_P(%rip)`. Inside the static module it jumps to a stub in `.text.awslc_bcm_support` that performs the `leaq` and jumps back.

#### Integrity testing

In order to actually implement the integrity test, a constructor function within the module calculates an HMAC from `module_start` to `module_end` using a fixed, all-zero key. It compares the result with the known-good value placed after `module_end`. If they don't match, it calls `exit` in an infinite loop.
Initially the known-good value will be incorrect. `inject_hash.go` calculates the correct value from the sample shared object and injects it into the object.

On AArch64, `adrp` relocations depend on the page (4KiB) of their target and the `:lo12:` relocations on the low 12 bits of its address, not only on distances. The redirector stubs are therefore 4KiB-aligned, which makes `bcm.o`'s `.text` 4KiB-aligned, so that the module has the same placement modulo 4KiB in the sample link and in every final link.

### Breaking the integrity test

The utility in `util/fipstools/break-hash.go` can be used to corrupt the FIPS module inside a binary and thus trigger a failure of the integrity test. Note that the binary must not be stripped, otherwise the utility will not be able to find the FIPS module.

![build process](./intcheck2.png)
