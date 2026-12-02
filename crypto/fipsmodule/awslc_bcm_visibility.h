// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// This header is force-included (with -include) ahead of every other header
// when compiling the static FIPS module (|AWSLC_FIPS_STATIC_MODULE|). It must
// not be included any other way.
//
// The static FIPS module's integrity hash is computed when the module is built,
// long before the final link. Every relocation in the hashed code must
// therefore be link-independent: it must resolve to something inside the
// module at a fixed distance. A reference to a symbol with default visibility
// is never link-independent, even when the symbol is defined in the module,
// because the symbol may be preempted and the compiler must go through the GOT.
//
// -fvisibility=hidden only applies to definitions. This pragma also applies to
// declarations, including those in system headers, so that references to
// symbols outside of the module are emitted as direct calls (later pointed at
// redirector stubs by util/fipstools/bcm_static_symbols) rather than GOT loads.
//
// Public API functions keep the visibility include/openssl/base.h gives them,
// which is "protected" in the module: still exported from any shared object
// that libcrypto.a is linked into, but not preemptable. This comment doesn't
// name base.h's export macro, because util/read_public_symbols reads every
// header that does, and this one fails outside the module build.

#if !defined(AWSLC_FIPS_STATIC_MODULE)
#error "awslc_bcm_visibility.h is only for the static FIPS module build"
#endif

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC visibility push(hidden)
#else
#error "The static FIPS module requires GCC or Clang"
#endif
