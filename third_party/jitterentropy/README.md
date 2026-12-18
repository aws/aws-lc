NOTE
=======================================

The source code in this directory is taken from CPU Jitter RNG library
version v3.4.0, available at:
https://github.com/smuellerDD/jitterentropy-library.

The following changes were made to the original source code to integrate
the library with AWS-LC:
* `asm volatile` was changed to `__asm__volatile`
* In `jitterentropy.h`, the `JENT_PRIVATE_STATIC` export decoration was
  widened from `_MSC_VER` to `_WIN32`. On PE targets
  `__attribute__((visibility("default")))` is a no-op, so under MinGW the
  `jent_*` symbols were never exported from `libcrypto.dll` and consumers of a
  shared build failed to link against them. Submitted upstream as
  https://github.com/smuellerDD/jitterentropy-library/pull/212.

Outside `jitterentropy-library/`, so `import.sh` leaves them alone:
* `awslc_jent_symbols.h` renames every external-linkage `jent_*` symbol to
  `awslc_jent_*`. It is force-included into each jitterentropy source by
  `CMakeLists.txt`. Distributions ship jitterentropy as a separate
  `libjitterentropy.so` whose `jent_*` symbols are unversioned, so with the
  upstream names the two copies could interpose on each other in one process,
  and a static link would hit duplicate symbols. When re-importing, add any new
  non-static `jent_*` function or variable to that header;
  `tests/ci/run_symbol_version_test.sh` fails if libcrypto still exports one.
* `awslc_jitterentropy.h` is what AWS-LC code includes instead of
  `jitterentropy.h`, so callers use the renamed names too.

The original README.md file starts below.

Hardware RNG based on CPU timing jitter
=======================================

The Jitter RNG provides a noise source using the CPU execution timing jitter.
It does not depend on any system resource other than a high-resolution time
stamp. It is a small-scale, yet fast entropy source that is viable in almost
all environments and on a lot of CPU architectures.

The implementation of the Jitter RNG is independent of any operating system.
As such, it could even run on baremetal without any operating system.

The design of the RNG is given in the documentation found in at
http://www.chronox.de/jent.html . This documentation also covers the full
assessment of the SP800-90B compliance as well as all required test code.

API
---

The API is documented in the man page jitterentropy.3.

To use the Jitter RNG, the header file jitterentropy.h must be included.

Build Instructions
==================

To generate the shared library `make` followed by `make install`.

Android
-------

To compile the code on Android, use the following Makefile:

arch/android/Android.mk	-- NDK make file template that can be used to directly
			   compile the CPU Jitter RNG code into Android binaries

Direct CPU instructions
-----------------------

If the function in jent_get_nstime is not available, you can replace the
jitterentropy-base-user.h with examples from the arch/ directory.

Testing
=======

There are numerous tests around the Jitter RNG. Yet, they are too big to be
loaded into the official repository. Email me, if you want them.

Version Numbers
===============
The version numbers for this library have the following schema:
MAJOR.MINOR.PATCHLEVEL

Changes in the major number implies API and ABI incompatible changes, or
functional changes that require consumer to be updated (as long as this
number is zero, the API is not considered stable and can change without a
bump of the major version).

Changes in the minor version are API compatible, but the ABI may change.
Functional enhancements only are added. Thus, a consumer can be left
unchanged if enhancements are not considered. The consumer only needs to
be recompiled.

Patchlevel changes are API / ABI compatible. No functional changes, no
enhancements are made. This release is a bug fixe release only. The
consumer can be left unchanged and does not need to be recompiled.

Author
======
Stephan Mueller <smueller@chronox.de>
