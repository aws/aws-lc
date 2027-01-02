// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// Renames every external-linkage symbol of the bundled CPU Jitter RNG from
// jent_* to awslc_jent_*.
//
// AWS-LC links its own copy of jitterentropy into libcrypto. Distributions also
// ship jitterentropy as a separate library (libjitterentropy.so), which exports
// the same jent_* names without symbol versions. If both end up in one process,
// the dynamic linker binds each jent_* reference to whichever library comes
// first in the lookup scope, so AWS-LC's entropy source can silently run the
// system copy's code, or a libjitterentropy user can run AWS-LC's. A static
// link of libcrypto.a with libjitterentropy.a fails with duplicate symbols.
// Renaming removes the overlap. Symbol versioning cannot: an unversioned
// definition satisfies a versioned reference.
//
// This header is force-included into every jitterentropy source file (see
// CMakeLists.txt in this directory) and included by awslc_jitterentropy.h,
// which is what AWS-LC code includes instead of jitterentropy.h, so definitions
// and callers always agree. It lives outside jitterentropy-library/ so that
// import.sh does not overwrite it.
//
// The list covers every non-static function in jitterentropy-library/src and
// every function declared in jitterentropy.h, across all build configurations
// (some, such as jent_notime_*, are only compiled with the internal timer).
// Type names (struct jent_notime_thread, jent_fips_failure_cb) have no linkage
// and are left alone. When re-importing jitterentropy, add any new non-static
// jent_* function or variable here; tests/ci/run_symbol_version_test.sh fails
// if libcrypto exports or defines a global jent_* symbol.
//
// This is applied before boringssl_prefix_symbols.h, so a BORINGSSL_PREFIX
// build prefixes the renamed awslc_jent_* names.

#ifndef AWSLC_JENT_SYMBOLS_H
#define AWSLC_JENT_SYMBOLS_H

#define jent_apt_init awslc_jent_apt_init
#define jent_apt_reinit awslc_jent_apt_reinit
#define jent_entropy_collector_alloc awslc_jent_entropy_collector_alloc
#define jent_entropy_collector_free awslc_jent_entropy_collector_free
#define jent_entropy_init awslc_jent_entropy_init
#define jent_entropy_init_ex awslc_jent_entropy_init_ex
#define jent_entropy_switch_notime_impl awslc_jent_entropy_switch_notime_impl
#define jent_gcd_analyze awslc_jent_gcd_analyze
#define jent_gcd_fini awslc_jent_gcd_fini
#define jent_gcd_get awslc_jent_gcd_get
#define jent_gcd_init awslc_jent_gcd_init
#define jent_gcd_selftest awslc_jent_gcd_selftest
#define jent_get_nstime_internal awslc_jent_get_nstime_internal
#define jent_health_cb_block_switch awslc_jent_health_cb_block_switch
#define jent_health_failure awslc_jent_health_failure
#define jent_lag_init awslc_jent_lag_init
#define jent_lfsr_var_stat awslc_jent_lfsr_var_stat
#define jent_measure_jitter awslc_jent_measure_jitter
#define jent_notime_block_switch awslc_jent_notime_block_switch
#define jent_notime_disable awslc_jent_notime_disable
#define jent_notime_enable awslc_jent_notime_enable
#define jent_notime_fini awslc_jent_notime_fini
#define jent_notime_force awslc_jent_notime_force
#define jent_notime_forced awslc_jent_notime_forced
#define jent_notime_init awslc_jent_notime_init
#define jent_notime_settick awslc_jent_notime_settick
#define jent_notime_switch awslc_jent_notime_switch
#define jent_notime_unsettick awslc_jent_notime_unsettick
#define jent_random_data awslc_jent_random_data
#define jent_read_entropy awslc_jent_read_entropy
#define jent_read_entropy_safe awslc_jent_read_entropy_safe
#define jent_read_random_block awslc_jent_read_random_block
#define jent_set_fips_failure_callback awslc_jent_set_fips_failure_callback
#define jent_set_fips_failure_callback_internal awslc_jent_set_fips_failure_callback_internal
#define jent_sha3_256_init awslc_jent_sha3_256_init
#define jent_sha3_alloc awslc_jent_sha3_alloc
#define jent_sha3_dealloc awslc_jent_sha3_dealloc
#define jent_sha3_final awslc_jent_sha3_final
#define jent_sha3_tester awslc_jent_sha3_tester
#define jent_sha3_update awslc_jent_sha3_update
#define jent_stuck awslc_jent_stuck
#define jent_time_entropy_init awslc_jent_time_entropy_init
#define jent_version awslc_jent_version

#endif  // AWSLC_JENT_SYMBOLS_H
