// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef OPENSSL_HEADER_CRYPTO_RAND_ENTROPY_INTERNAL_H
#define OPENSSL_HEADER_CRYPTO_RAND_ENTROPY_INTERNAL_H

#include <openssl/ctrdrbg.h>
#include <openssl/rand.h>

#include "../../cpucap/internal.h"

#if defined(__cplusplus)
extern "C" {
#endif

#define OVERRIDDEN_ENTROPY_SOURCE 0
#define TREE_DRBG_JITTER_ENTROPY_SOURCE 1
#define OPT_OUT_CPU_JITTER_ENTROPY_SOURCE 2
#define TREE_DRBG_JITTER_WITH_OS_FALLBACK_ENTROPY_SOURCE 3

#define ENTROPY_JITTER_MAX_NUM_TRIES (3)

// TREE_JITTER_MAX_OSR is the highest oversampling rate the Jitter-with-OS-
// fallback configuration tries. It matches |jent_read_entropy_safe|'s cutoff.
#define TREE_JITTER_MAX_OSR 20

// TREE_JITTER_GLOBAL_DRBG_MAX_GENERATE = 2^24
#define TREE_JITTER_GLOBAL_DRBG_MAX_GENERATE 0x1000000
// TREE_JITTER_THREAD_DRBG_MAX_GENERATE = 2^20
#define TREE_JITTER_THREAD_DRBG_MAX_GENERATE 0x100000

struct entropy_source_t {
  void *state;
  const struct entropy_source_methods *methods;
};

struct entropy_source_methods {
  int (*initialize)(struct entropy_source_t *entropy_source);
  void (*zeroize_thread)(struct entropy_source_t *entropy_source);
  void (*free_thread)(struct entropy_source_t *entropy_source);
  int (*get_seed)(const struct entropy_source_t *entropy_source,
    uint8_t seed[CTR_DRBG_ENTROPY_LEN]);
  int (*get_extra_entropy)(const struct entropy_source_t *entropy_source,
    uint8_t extra_entropy[CTR_DRBG_ENTROPY_LEN]);
  int (*get_prediction_resistance)(const struct entropy_source_t *entropy_source,
    uint8_t pred_resistance[RAND_PRED_RESISTANCE_LEN]);
  int id;
};

// get_entropy_source will return an entropy source configured for the platform.
struct entropy_source_t * get_entropy_source(void);

// override_entropy_source_method_FOR_TESTING will override the global
// entropy source that is assigned when calling |get_entropy_source|.
// |override_entropy_source_method_FOR_TESTING| can be called multiple times but
// it's designed to allow overriding the entropy source for testing purposes at
// the start of a process.
OPENSSL_EXPORT void override_entropy_source_method_FOR_TESTING(
  const struct entropy_source_methods *override_entropy_source_methods);

OPENSSL_EXPORT int get_entropy_source_method_id_FOR_TESTING(void);

// entropy_source_uses_cpu_jitter reports the active root source without
// initializing the tree. Before initialization, it reports the configured
// initial source. Source configuration and active source are distinct.
int entropy_source_uses_cpu_jitter(void);

#if !defined(DISABLE_CPU_JITTER_ENTROPY)
  // Root providers own their state; the global tree owns the provider's
  // lifetime and serializes all callbacks. Methods remain fixed even if a
  // provider's explicitly configured policy permits changing sources. A zero
  // return from |initialize| or |get_seed| is fatal: the tree aborts rather
  // than run without a seed.
  struct tree_root_entropy_source {
    void *state;
    const struct tree_root_entropy_source_methods *methods;
  };

  struct tree_root_entropy_source_methods {
    int (*initialize)(struct tree_root_entropy_source *source);
    int (*get_seed)(struct tree_root_entropy_source *source,
                    uint8_t seed[CTR_DRBG_ENTROPY_LEN]);
    void (*cleanup)(struct tree_root_entropy_source *source);
    int (*is_cpu_jitter)(const struct tree_root_entropy_source *source);
  };

  // Selects the process-wide tree root policy in entropy_sources.c. This is
  // independent of test-only overrides of the frontend entropy interface.
  const struct tree_root_entropy_source_methods *
  get_tree_root_entropy_source_methods(void);
  int tree_jitter_root_is_cpu_jitter(void);

  OPENSSL_EXPORT int tree_jitter_initialize(struct entropy_source_t *entropy_source);
  OPENSSL_EXPORT void tree_jitter_zeroize_thread_drbg(struct entropy_source_t *entropy_source);
  OPENSSL_EXPORT void tree_jitter_free_thread_drbg(struct entropy_source_t *entropy_source);
  OPENSSL_EXPORT int tree_jitter_get_seed(
    const struct entropy_source_t *entropy_source, uint8_t seed[CTR_DRBG_ENTROPY_LEN]);

  // tree_jitter_zeroize_reseed_material_FOR_TESTING exposes the material that
  // the tree-DRBG zeroization reseeds with. It fills |out| and returns 1 if
  // the operating system entropy source was called, 0 if |out| was zeroed
  // instead. On Windows it must be the latter: the zeroization can run from a
  // |DLL_PROCESS_DETACH| where reaching |CRYPTO_sysrand| is unsafe. See
  // https://github.com/aws/aws-lc/issues/3540.
  OPENSSL_EXPORT int tree_jitter_zeroize_reseed_material_FOR_TESTING(
    uint8_t out[CTR_DRBG_ENTROPY_LEN]);

  struct rand_data;

  // tree_jitter_get_root_seed_FOR_TESTING exercises the configured root
  // provider with |*jitter_ec|. The collector may be replaced or, if the
  // policy permits OS fallback, freed and set to NULL. Aborts if the provider
  // returns failure. Must not run concurrently with other Jitter users.
  OPENSSL_EXPORT void tree_jitter_get_root_seed_FOR_TESTING(
    struct rand_data **jitter_ec, uint8_t seed_out[CTR_DRBG_ENTROPY_LEN]);

#if !defined(BORINGSSL_FIPS)
  // tree_jitter_test_hooks replaces the Jitter Entropy calls made by the
  // Jitter-with-OS-fallback root provider, for failure injection. All members
  // must be set. |read_entropy| returns a byte count or a Jitter error code.
  // FIPS builds omit the hooks so the module's Jitter calls cannot be
  // redirected.
  struct tree_jitter_test_hooks {
    int (*power_up)(unsigned int osr, unsigned int flags);
    struct rand_data *(*collector_alloc)(unsigned int osr, unsigned int flags);
    int (*read_entropy)(struct rand_data **jitter_ec,
                       uint8_t seed_out[CTR_DRBG_ENTROPY_LEN]);
  };

  // tree_jitter_set_hooks_FOR_TESTING installs |hooks|, or restores the real
  // calls if NULL. Install before the tree DRBG initializes. |hooks| must stay
  // valid until reset to NULL or process exit.
  OPENSSL_EXPORT void tree_jitter_set_hooks_FOR_TESTING(
    const struct tree_jitter_test_hooks *hooks);
#endif  // !defined(BORINGSSL_FIPS)
#else // !defined(DISABLE_CPU_JITTER_ENTROPY)
  // Define stubs for tree-DRBG functions that implements the entropy source
  // interface.
  static inline int tree_jitter_root_is_cpu_jitter(void) { return 0; }
  static inline int tree_jitter_initialize(struct entropy_source_t *entropy_source) { return 0; }
  static inline void tree_jitter_zeroize_thread_drbg(struct entropy_source_t *entropy_source) { abort(); }
  static inline void tree_jitter_free_thread_drbg(struct entropy_source_t *entropy_source) { abort(); }
  static inline int tree_jitter_get_seed(const struct entropy_source_t *entropy_source, uint8_t seed[CTR_DRBG_ENTROPY_LEN]) { return 0; }
#endif // !defined(DISABLE_CPU_JITTER_ENTROPY)

// hw_rng_multiple8_with_retry_FOR_TESTING exposes the retry logic that
// |rndr_multiple8| and |rdrand_multiple8| use, but with an injectable hardware
// rng |hw_rng|. This allows testing the retry logic on any platform and without
// depending on transient hardware rng failures actually occurring.
// |max_attempts| must be positive.
// Outputs 1 on success, 0 otherwise.
OPENSSL_EXPORT int hw_rng_multiple8_with_retry_FOR_TESTING(
  int (*hw_rng)(uint8_t *buf, size_t len), uint8_t *buf, size_t len,
  size_t max_attempts);

// A read of the rndr system register can fail transiently [1]: if a random
// number cannot be returned "in a reasonable period of time", PSTATE.NZCV is
// set to 0b0100 and the returned value is 0. This has been observed in the wild
// per [2].
// The Arm architecture does not specify a failure probability. Therefore, use
// the same attempt bound as for rdrand.
// [1] https://developer.arm.com/documentation/ddi0601/2024-09/AArch64-Registers/RNDR--Random-Number
// [2] https://github.com/aws/aws-lc/issues/3453
#define RNDR_MAX_ATTEMPTS 10
OPENSSL_STATIC_ASSERT(RNDR_MAX_ATTEMPTS > 0, rndr_max_attempts_must_be_positive)

// rndr_multiple8 writes |len| number of bytes to |buf| generated using the
// rndr instruction. |len| must be a multiple of 8. Makes up to
// |RNDR_MAX_ATTEMPTS| attempts, because a read of rndr is allowed to fail
// transiently.
// Outputs 1 on success, 0 otherwise.
OPENSSL_EXPORT int rndr_multiple8(uint8_t *buf, const size_t len);

// have_hw_rng_aarch64_for_testing wraps |have_hw_rng_aarch64| to allow usage
// in testing.
OPENSSL_EXPORT int have_hw_rng_aarch64_for_testing(void);

#if defined(OPENSSL_AARCH64) && !defined(OPENSSL_NO_ASM)

// CRYPTO_rndr_multiple8 writes |len| number of bytes to |buf| generated using
// the rndr instruction. |len| must be a multiple of 8 and positive.
// Outputs 1 on success, 0 otherwise.
int CRYPTO_rndr_multiple8(uint8_t *out, size_t out_len);

// Returns 1 if Armv8-A instruction rndr is available, 0 otherwise.
OPENSSL_INLINE int have_hw_rng_aarch64(void) {
  return CRYPTO_is_ARMv8_RNDR_capable();
}

#else  // defined(OPENSSL_AARCH64) && !defined(OPENSSL_NO_ASM)

OPENSSL_INLINE int CRYPTO_rndr_multiple8(uint8_t *out, size_t out_len) {
  return 0;
}

OPENSSL_INLINE int have_hw_rng_aarch64(void) {
  return 0;
}

#endif  // defined(OPENSSL_AARCH64) && !defined(OPENSSL_NO_ASM)

// rdrand maximum attempts as suggested by:
// Intel® Digital Random Number Generator (DRNG) Software Implementation Guide
// Revision 2.1
// https://software.intel.com/content/www/us/en/develop/articles/intel-digital-random-number-generator-drng-software-implementation-guide.html
#define RDRAND_MAX_ATTEMPTS 10
OPENSSL_STATIC_ASSERT(RDRAND_MAX_ATTEMPTS > 0, rdrand_max_attempts_must_be_positive)

// rdrand_multiple8 writes |len| number of bytes to |buf| generated using the
// rdrand instruction. |len| must be a multiple of 8. Makes up to
// |RDRAND_MAX_ATTEMPTS| attempts, because a read of rdrand is allowed to fail
// transiently.
// Outputs 1 on success, 0 otherwise.
OPENSSL_EXPORT int rdrand_multiple8(uint8_t *buf, size_t len);

// have_hw_rng_x86_64_for_testing wraps |have_hw_rng_x86_64| to allow usage
// in testing.
OPENSSL_EXPORT int have_hw_rng_x86_64_for_testing(void);

#if defined(OPENSSL_X86_64) && !defined(OPENSSL_NO_ASM)

// Certain operating environments will disable RDRAND for both security and
// performance reasons. See initialization of CPU capability vector for details.
// At the moment, we must implement this logic there because the CPU capability
// vector does not carry CPU family/model information which is required to
// determine restrictions.
OPENSSL_INLINE int have_hw_rng_x86_64(void) {
  return CRYPTO_is_RDRAND_capable();
}

// CRYPTO_rdrand_multiple8 writes |len| number of bytes to |buf| generated using
// the rdrand instruction. |len| must be a multiple of 8 and positive.
// Outputs 1 on success, 0 otherwise.
int CRYPTO_rdrand_multiple8(uint8_t *buf, size_t len);

#else  // defined(OPENSSL_X86_64) && !defined(OPENSSL_NO_ASM)

OPENSSL_INLINE int CRYPTO_rdrand_multiple8(uint8_t *buf, size_t len) {
  return 0;
}

OPENSSL_INLINE int have_hw_rng_x86_64(void) {
  return 0;
}

#endif  // defined(OPENSSL_X86_64) && !defined(OPENSSL_NO_ASM)

struct test_tree_drbg_t {
  uint64_t thread_generate_calls_since_seed;
  uint64_t thread_reseed_calls_since_initialization;
  uint64_t global_generate_calls_since_seed;
  uint64_t global_reseed_calls_since_initialization;
};

// get_thread_and_global_tree_drbg_calls_FOR_TESTING returns the number of
// generate calls since seed/reseed for the tread-local and global tree-DRBG.
// In addition, it returns the number of reseeds applied on the tread-local and
// global tree-DRBG. These values of copied to |test_tree_drbg|.
OPENSSL_EXPORT int get_thread_and_global_tree_drbg_calls_FOR_TESTING(
  const struct entropy_source_t *entropy_source,
  struct test_tree_drbg_t *test_tree_drbg);

// set_thread_and_global_tree_drbg_reseed_counter_FOR_TESTING sets the reseed
// counter for either the tread-local and/or global tree-DRBG. If either of
// |thread_reseed_calls| or |global_reseed_calls| are equal to 0, their
// reseed counter is not set.
OPENSSL_EXPORT int set_thread_and_global_tree_drbg_reseed_counter_FOR_TESTING(
  struct entropy_source_t *entropy_source, uint64_t thread_reseed_calls,
  uint64_t global_reseed_calls);

#if defined(__cplusplus)
}  // extern C
#endif

#endif  // OPENSSL_HEADER_CRYPTO_RAND_ENTROPY_INTERNAL_H
