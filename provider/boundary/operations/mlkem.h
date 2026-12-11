// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_BOUNDARY_OPERATIONS_MLKEM_H
#define AWSLC_PROVIDER_BOUNDARY_OPERATIONS_MLKEM_H

// The ML-KEM entry points the back side implements. A key is an AWS-LC
// EVP_PKEY that is never mutated once built, so a reference may be shared.

#include <stddef.h>

#if defined(__cplusplus)
extern "C" {
#endif

typedef enum {
  AWSLC_PROV_MLKEM_512 = 0,
  AWSLC_PROV_MLKEM_768,
  AWSLC_PROV_MLKEM_1024,
  AWSLC_PROV_MLKEM_VARIANT_COUNT
} AWSLC_PROV_MLKEM_VARIANT;

// The FIPS 203 key generation seed d||z, the same length for every variant.
#define AWSLC_PROV_MLKEM_SEED_LEN 64

// |variant|'s ciphertext length, or zero.
size_t awslc_prov_be_mlkem_ciphertext_len(AWSLC_PROV_MLKEM_VARIANT variant);

// A new private key that AWS-LC parses and validates from the 64-byte |seed|,
// the FIPS 203 decapsulation key |priv|, or both, wrapped as the matching
// draft-ietf-lamps-kyber-certificates PKCS#8 private key. A NULL pointer is an
// absent value. The key keeps any seed it was given.
void *awslc_prov_be_mlkem_new_private(AWSLC_PROV_MLKEM_VARIANT variant,
                                      const unsigned char *seed,
                                      size_t seed_len,
                                      const unsigned char *priv,
                                      size_t priv_len);

// A new public key from the FIPS 203 encapsulation key |pub|.
void *awslc_prov_be_mlkem_new_public(AWSLC_PROV_MLKEM_VARIANT variant,
                                     const unsigned char *pub, size_t pub_len);

// A new key holding only |key|'s public key.
void *awslc_prov_be_mlkem_new_public_copy(const void *key);

// A new key pair from |seed|, or from AWS-LC's DRBG when |seed| is NULL. The
// key keeps its seed.
void *awslc_prov_be_mlkem_generate(AWSLC_PROV_MLKEM_VARIANT variant,
                                   const unsigned char *seed, size_t seed_len);

void awslc_prov_be_mlkem_free(void *key);
int awslc_prov_be_mlkem_up_ref(void *key);

// Whether |key| holds the seed it was expanded from. Leaves AWS-LC's queue as
// it found it.
int awslc_prov_be_mlkem_has_seed(const void *key);

// Write |key|'s public key, decapsulation key, or seed into |out_size| bytes
// at |out|. A NULL |out| sets |*out_len| to the length; an |out_size| short of
// it fails.
int awslc_prov_be_mlkem_get_public(const void *key, unsigned char *out,
                                   size_t out_size, size_t *out_len);
int awslc_prov_be_mlkem_get_private(const void *key, unsigned char *out,
                                    size_t out_size, size_t *out_len);
int awslc_prov_be_mlkem_get_seed(const void *key, unsigned char *out,
                                 size_t out_size, size_t *out_len);

// Whether |pub| is exactly |key|'s public key.
int awslc_prov_be_mlkem_public_key_matches(const void *key,
                                           const unsigned char *pub,
                                           size_t pub_len);

// Whether |a| and |b| are the same variant with the same public key.
int awslc_prov_be_mlkem_public_equal(const void *a, const void *b);

// AWS-LC's validation of |key|'s public key, and with |include_private| of
// the whole pair, including a pairwise consistency test.
int awslc_prov_be_mlkem_check(const void *key, int include_private);

// Encapsulate to |key|. NULL |ciphertext| and |shared_secret| set both
// lengths. Otherwise each length is the buffer's size on input and the bytes
// written on output.
int awslc_prov_be_mlkem_encapsulate(const void *key, unsigned char *ciphertext,
                                    size_t *ciphertext_len,
                                    unsigned char *shared_secret,
                                    size_t *shared_secret_len);

// Decapsulate |ciphertext| with |key|. A NULL |shared_secret| sets
// |*shared_secret_len|; otherwise it is the buffer's size on input and the
// bytes written on output.
int awslc_prov_be_mlkem_decapsulate(const void *key,
                                    unsigned char *shared_secret,
                                    size_t *shared_secret_len,
                                    const unsigned char *ciphertext,
                                    size_t ciphertext_len);

#if defined(__cplusplus)
}  // extern "C"
#endif

#endif  // AWSLC_PROVIDER_BOUNDARY_OPERATIONS_MLKEM_H
