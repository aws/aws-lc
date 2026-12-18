// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC
#include <openssl/evp.h>
#include <openssl/mem.h>
#include <openssl/base.h>

#include "../delocate.h"
#include "../../evp_extra/internal.h"
#include "../ml_dsa/ml_dsa.h"
#include "../slh_dsa/slh_dsa.h"
#include "internal.h"

// ML-DSA OIDs as defined within:
// https://csrc.nist.gov/projects/computer-security-objects-register/algorithm-registration
//2.16.840.1.101.3.4.3.17
static const uint8_t kOIDMLDSA44[]  = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x11};
//2.16.840.1.101.3.4.3.18
static const uint8_t kOIDMLDSA65[]  = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x12};
//2.16.840.1.101.3.4.3.19
static const uint8_t kOIDMLDSA87[]  = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x13};

// SLH-DSA OIDs from the same registry, and HashSLH-DSA OIDs from RFC 9909,
// Section 3.
//2.16.840.1.101.3.4.3.26
static const uint8_t kOIDSLHDSASHAKE128s[] = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1a};
//2.16.840.1.101.3.4.3.28
static const uint8_t kOIDSLHDSASHAKE192s[] = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1c};
//2.16.840.1.101.3.4.3.30
static const uint8_t kOIDSLHDSASHAKE256s[] = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1e};
//2.16.840.1.101.3.4.3.41
static const uint8_t kOIDHashSLHDSASHAKE128s[] = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x29};
//2.16.840.1.101.3.4.3.43
static const uint8_t kOIDHashSLHDSASHAKE192s[] = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x2b};
//2.16.840.1.101.3.4.3.45
static const uint8_t kOIDHashSLHDSASHAKE256s[] = {0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x2d};

// PQDSA functions: these are init/new/clear/free/get_sig functions for PQDSA_KEY
// These are analagous to the ec_key functions in crypto/fipsmodule/ec/ec_key.c

PQDSA_KEY *PQDSA_KEY_new(void) {
  PQDSA_KEY *ret = OPENSSL_zalloc(sizeof(PQDSA_KEY));
  if (ret == NULL) {
    return NULL;
  }

  return ret;
}

static void PQDSA_KEY_clear(PQDSA_KEY *key) {
  key->pqdsa = NULL;
  OPENSSL_free(key->public_key);
  OPENSSL_free(key->private_key);
  OPENSSL_free(key->seed);
  key->public_key = NULL;
  key->private_key = NULL;
  key->seed = NULL;
}

int PQDSA_KEY_init(PQDSA_KEY *key, const PQDSA *pqdsa) {
  if (key == NULL || pqdsa == NULL) {
    return 0;
  }
  // If the key is already initialized clear it.
  PQDSA_KEY_clear(key);

  key->pqdsa = pqdsa;
  key->public_key = OPENSSL_zalloc(pqdsa->public_key_len);
  key->private_key = OPENSSL_zalloc(pqdsa->private_key_len);
  key->seed = OPENSSL_zalloc(pqdsa->keygen_seed_len);
  if (key->public_key == NULL || key->private_key == NULL || key->seed == NULL) {
    PQDSA_KEY_clear(key);
    return 0;
  }
  return 1;
}

void PQDSA_KEY_free(PQDSA_KEY *key) {
  if (key == NULL) {
    return;
  }
  PQDSA_KEY_clear(key);
  OPENSSL_free(key);
}

const PQDSA *PQDSA_KEY_get0_dsa(PQDSA_KEY* key) {
  if (key == NULL) {
    return NULL;
  }
  return key->pqdsa;
}

int PQDSA_KEY_set_raw_public_key(PQDSA_KEY *key, CBS *in) {
  // Check if the parsed length corresponds with the expected length.
  if (CBS_len(in) != key->pqdsa->public_key_len) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_BUFFER_SIZE);
    return 0;
  }

  OPENSSL_free(key->public_key);
  key->public_key = OPENSSL_memdup(CBS_data(in), key->pqdsa->public_key_len);
  if (key->public_key == NULL) {
    return 0;
  }

  return 1;
}

int PQDSA_KEY_set_raw_keypair_from_seed(PQDSA_KEY *key, CBS *in) {
  // Check if the parsed length corresponds with the expected length.
  if (CBS_len(in) != key->pqdsa->keygen_seed_len) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_BUFFER_SIZE);
    return 0;
  }

  int ret = 0;
  uint8_t *public_key = OPENSSL_malloc(key->pqdsa->public_key_len);
  uint8_t *private_key = OPENSSL_malloc(key->pqdsa->private_key_len);
  uint8_t *seed = OPENSSL_malloc(key->pqdsa->keygen_seed_len);
  if (public_key == NULL || private_key == NULL || seed == NULL) {
    goto err;
  }

  if (!key->pqdsa->method->pqdsa_keygen_internal(public_key, private_key,
                                                  CBS_data(in))) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_DECODE_ERROR);
    goto err;
  }

  if (!CBS_copy_bytes(in, seed, key->pqdsa->keygen_seed_len)) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_DECODE_ERROR);
    goto err;
  }

  // Success: transfer ownership to key.
  OPENSSL_free(key->public_key);
  OPENSSL_free(key->private_key);
  OPENSSL_free(key->seed);
  key->public_key = public_key;
  key->private_key = private_key;
  key->seed = seed;
  public_key = NULL;
  private_key = NULL;
  seed = NULL;
  ret = 1;

err:
  OPENSSL_free(public_key);
  OPENSSL_free(private_key);
  OPENSSL_free(seed);
  return ret;
}

int PQDSA_KEY_set_raw_private_key(PQDSA_KEY *key, CBS *in) {
  // Check if the parsed length corresponds with the expected length.
  if (CBS_len(in) != key->pqdsa->private_key_len) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_BUFFER_SIZE);
    return 0;
  }

  int ret = 0;
  uint8_t *private_key = OPENSSL_memdup(CBS_data(in), key->pqdsa->private_key_len);
  uint8_t *public_key = OPENSSL_malloc(key->pqdsa->public_key_len);
  if (private_key == NULL || public_key == NULL) {
    goto err;
  }

  if (!key->pqdsa->method->pqdsa_pack_pk_from_sk(public_key, private_key)) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_DECODE_ERROR);
    goto err;
  }

  // Success: transfer ownership to key.
  OPENSSL_free(key->public_key);
  OPENSSL_free(key->private_key);
  OPENSSL_free(key->seed);
  key->public_key = public_key;
  key->private_key = private_key;
  key->seed = NULL;
  public_key = NULL;
  private_key = NULL;
  ret = 1;

err:
  OPENSSL_free(public_key);
  OPENSSL_free(private_key);
  return ret;
}

/*
 * Sets up a PQDSA_KEY structure using both a seed and an expanded private key.
 * This function is used when both the seed and expanded key are provided in the
 * ASN.1 encoding.
 *
 * The function performs the following steps:
 * 1. Generates a keypair from the provided seed.
 * 2. Derives a public key from the provided expanded private key.
 * 3. Compares the public keys from steps 1 and 2 to ensure consistency.
 * 4. If consistent, stores the seed, expanded private key, and derived public key
 *    in the PQDSA_KEY structure.
 */
int PQDSA_KEY_set_raw_keypair_from_both(PQDSA_KEY *key, CBS *seed,
                                        CBS *expanded_key) {
  // Check if the parsed length corresponds with the expected length.
  if (CBS_len(seed) != key->pqdsa->keygen_seed_len ||
      CBS_len(expanded_key) != key->pqdsa->private_key_len) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_BUFFER_SIZE);
    return 0;
  }

  int ret = 0;
  uint8_t *seed_public_key = NULL;
  uint8_t *seed_private_key = NULL;
  uint8_t *expanded_public_key = NULL;
  uint8_t *new_private_key = NULL;
  uint8_t *new_seed = NULL;

  // Allocate temp buffers for seed-derived keypair.
  seed_public_key = OPENSSL_malloc(key->pqdsa->public_key_len);
  seed_private_key = OPENSSL_malloc(key->pqdsa->private_key_len);
  if (seed_public_key == NULL || seed_private_key == NULL) {
    goto err;
  }

  // Generate keypair from seed.
  if (!key->pqdsa->method->pqdsa_keygen_internal(seed_public_key,
                                                 seed_private_key,
                                                 CBS_data(seed))) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_DECODE_ERROR);
    goto err;
  }

  // Derive public key from the expanded private key.
  expanded_public_key = OPENSSL_malloc(key->pqdsa->public_key_len);
  if (expanded_public_key == NULL) {
    goto err;
  }

  if (!key->pqdsa->method->pqdsa_pack_pk_from_sk(expanded_public_key,
                                                 CBS_data(expanded_key))) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_DECODE_ERROR);
    goto err;
  }

  // Compare public keys for consistency.
  if (CRYPTO_memcmp(seed_public_key, expanded_public_key,
                    key->pqdsa->public_key_len) != 0) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_DECODE_ERROR);
    goto err;
  }

  // Allocate final copies of private key and seed.
  new_private_key = OPENSSL_memdup(CBS_data(expanded_key),
                                   key->pqdsa->private_key_len);
  new_seed = OPENSSL_memdup(CBS_data(seed), key->pqdsa->keygen_seed_len);
  if (new_private_key == NULL || new_seed == NULL) {
    goto err;
  }

  // Success: transfer ownership to key.
  OPENSSL_free(key->public_key);
  OPENSSL_free(key->private_key);
  OPENSSL_free(key->seed);
  key->public_key = expanded_public_key;
  key->private_key = new_private_key;
  key->seed = new_seed;
  expanded_public_key = NULL;
  new_private_key = NULL;
  new_seed = NULL;
  ret = 1;

err:
  OPENSSL_free(seed_public_key);
  OPENSSL_free(seed_private_key);
  OPENSSL_free(expanded_public_key);
  OPENSSL_free(new_private_key);
  OPENSSL_free(new_seed);
  return ret;
}

DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_ml_dsa_44_method) {
  out->pqdsa_keygen = ml_dsa_44_keypair;
  out->pqdsa_keygen_internal = ml_dsa_44_keypair_internal;
  out->pqdsa_sign_message = ml_dsa_44_sign;
  out->pqdsa_sign = ml_dsa_extmu_44_sign;
  out->pqdsa_verify_message = ml_dsa_44_verify;
  out->pqdsa_verify = ml_dsa_extmu_44_verify;
  out->pqdsa_pack_pk_from_sk = ml_dsa_44_pack_pk_from_sk;
}

DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_ml_dsa_65_method) {
  out->pqdsa_keygen = ml_dsa_65_keypair;
  out->pqdsa_keygen_internal = ml_dsa_65_keypair_internal;
  out->pqdsa_sign_message = ml_dsa_65_sign;
  out->pqdsa_sign = ml_dsa_extmu_65_sign;
  out->pqdsa_verify_message = ml_dsa_65_verify;
  out->pqdsa_verify = ml_dsa_extmu_65_verify;
  out->pqdsa_pack_pk_from_sk = ml_dsa_65_pack_pk_from_sk;
}

DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_ml_dsa_87_method) {
  out->pqdsa_keygen = ml_dsa_87_keypair;
  out->pqdsa_keygen_internal = ml_dsa_87_keypair_internal;
  out->pqdsa_sign_message = ml_dsa_87_sign;
  out->pqdsa_sign = ml_dsa_extmu_87_sign;
  out->pqdsa_verify_message = ml_dsa_87_verify;
  out->pqdsa_verify = ml_dsa_extmu_87_verify;
  out->pqdsa_pack_pk_from_sk = ml_dsa_87_pack_pk_from_sk;
}

DEFINE_LOCAL_DATA(PQDSA, sig_ml_dsa_44) {
  out->nid = NID_MLDSA44;
  out->oid = kOIDMLDSA44;
  out->oid_len = sizeof(kOIDMLDSA44);
  out->comment = "MLDSA44";
  out->public_key_len = MLDSA44_PUBLIC_KEY_BYTES;
  out->private_key_len = MLDSA44_PRIVATE_KEY_BYTES;
  out->signature_len = MLDSA44_SIGNATURE_BYTES;
  out->keygen_seed_len = MLDSA44_KEYGEN_SEED_BYTES;
  out->sign_seed_len = MLDSA44_SIGNATURE_SEED_BYTES;
  out->digest_len = MLDSA44_EXTMU_BYTES;
  out->method = sig_ml_dsa_44_method();
}

DEFINE_LOCAL_DATA(PQDSA, sig_ml_dsa_65) {
  out->nid = NID_MLDSA65;
  out->oid = kOIDMLDSA65;
  out->oid_len = sizeof(kOIDMLDSA65);
  out->comment = "MLDSA65";
  out->public_key_len = MLDSA65_PUBLIC_KEY_BYTES;
  out->private_key_len = MLDSA65_PRIVATE_KEY_BYTES;
  out->signature_len = MLDSA65_SIGNATURE_BYTES;
  out->keygen_seed_len = MLDSA65_KEYGEN_SEED_BYTES;
  out->sign_seed_len = MLDSA65_SIGNATURE_SEED_BYTES;
  out->digest_len = MLDSA65_EXTMU_BYTES;
  out->method = sig_ml_dsa_65_method();
}

DEFINE_LOCAL_DATA(PQDSA, sig_ml_dsa_87) {
  out->nid = NID_MLDSA87;
  out->oid = kOIDMLDSA87;
  out->oid_len = sizeof(kOIDMLDSA87);
  out->comment = "MLDSA87";
  out->public_key_len = MLDSA87_PUBLIC_KEY_BYTES;
  out->private_key_len = MLDSA87_PRIVATE_KEY_BYTES;
  out->signature_len = MLDSA87_SIGNATURE_BYTES;
  out->keygen_seed_len = MLDSA87_KEYGEN_SEED_BYTES;
  out->sign_seed_len = MLDSA87_SIGNATURE_SEED_BYTES;
  out->digest_len = MLDSA87_EXTMU_BYTES;
  out->method = sig_ml_dsa_87_method();
}

// SLH-DSA (FIPS 205).
//
// |PQDSA_METHOD| functions take no parameter set, so these macros define a
// wrapper of each |slh_dsa_*| function for each NID. A key's NID fixes its mode
// (RFC 9909, Section 8): pure SLH-DSA NIDs sign the message, and HashSLH-DSA
// NIDs sign its digest with the NID's pre-hash function, both through
// |EVP_DigestSign|. Only HashSLH-DSA NIDs have a digest mode, for
// |EVP_PKEY_sign|, which takes the context string.

// SLHDSA_KEY_FUNCTIONS defines the key functions of |name|, whose parameter set
// is |params_fn()|.
#define SLHDSA_KEY_FUNCTIONS(name, params_fn)                                  \
  /* The seed is SK.seed || SK.prf || PK.seed, the first 3n bytes of the      \
   * private key, which is the input to |slh_dsa_keypair_internal|. */        \
  static int name##_keypair(uint8_t *public_key, uint8_t *private_key,        \
                            uint8_t *seed) {                                  \
    const SLHDSA_PARAMS *params = params_fn();                                \
    if (!slh_dsa_keypair(params, public_key, slh_dsa_public_key_bytes(params), \
                         private_key, slh_dsa_private_key_bytes(params))) {   \
      return 0;                                                               \
    }                                                                         \
    OPENSSL_memcpy(seed, private_key, slh_dsa_seed_bytes(params));            \
    return 1;                                                                 \
  }                                                                           \
                                                                              \
  static int name##_keypair_internal(uint8_t *public_key,                     \
                                     uint8_t *private_key,                    \
                                     const uint8_t *seed) {                   \
    const SLHDSA_PARAMS *params = params_fn();                                \
    return slh_dsa_keypair_internal(                                          \
        params, public_key, slh_dsa_public_key_bytes(params), private_key,    \
        slh_dsa_private_key_bytes(params), seed, slh_dsa_seed_bytes(params)); \
  }                                                                           \
                                                                              \
  /* The public key is the last 2n bytes of the private key. This does not    \
   * check PK.root, which costs about as much as key generation: that is      \
   * |name##_check_private_key|. */                                           \
  static int name##_pack_pk_from_sk(uint8_t *public_key,                      \
                                    const uint8_t *private_key) {             \
    const SLHDSA_PARAMS *params = params_fn();                                \
    const size_t pk_len = slh_dsa_public_key_bytes(params);                   \
    OPENSSL_memcpy(public_key,                                                \
                   private_key + slh_dsa_private_key_bytes(params) - pk_len,  \
                   pk_len);                                                   \
    return 1;                                                                 \
  }                                                                           \
                                                                              \
  static int name##_check_private_key(const uint8_t *private_key) {           \
    const SLHDSA_PARAMS *params = params_fn();                                \
    return slh_dsa_check_private_key(params, private_key,                     \
                                     slh_dsa_private_key_bytes(params));      \
  }

// SLHDSA_PURE_FUNCTIONS defines the pure SLH-DSA functions of |name|.
#define SLHDSA_PURE_FUNCTIONS(name, params_fn)                                 \
  SLHDSA_KEY_FUNCTIONS(name, params_fn)                                       \
                                                                              \
  static int name##_sign_message(const uint8_t *private_key, uint8_t *sig,    \
                                 size_t *sig_len, const uint8_t *message,     \
                                 size_t message_len, const uint8_t *ctx,      \
                                 size_t ctx_len) {                            \
    const SLHDSA_PARAMS *params = params_fn();                                \
    if (!slh_dsa_sign(params, sig, slh_dsa_signature_bytes(params),           \
                      private_key, slh_dsa_private_key_bytes(params),         \
                      message, message_len, ctx, ctx_len)) {                  \
      return 0;                                                               \
    }                                                                         \
    *sig_len = slh_dsa_signature_bytes(params);                               \
    return 1;                                                                 \
  }                                                                           \
                                                                              \
  static int name##_verify_message(const uint8_t *public_key,                 \
                                   const uint8_t *sig, size_t sig_len,        \
                                   const uint8_t *message,                    \
                                   size_t message_len, const uint8_t *ctx,    \
                                   size_t ctx_len) {                          \
    const SLHDSA_PARAMS *params = params_fn();                                \
    return slh_dsa_verify(params, sig, sig_len, public_key,                   \
                          slh_dsa_public_key_bytes(params), message,          \
                          message_len, ctx, ctx_len);                         \
  }

// SLHDSA_HASH_FUNCTIONS defines the HashSLH-DSA functions of |name|, whose
// pre-hash function is |hash_nid|.
#define SLHDSA_HASH_FUNCTIONS(name, params_fn, hash_nid)                       \
  SLHDSA_KEY_FUNCTIONS(name, params_fn)                                       \
                                                                              \
  static int name##_sign_message(const uint8_t *private_key, uint8_t *sig,    \
                                 size_t *sig_len, const uint8_t *message,     \
                                 size_t message_len, const uint8_t *ctx,      \
                                 size_t ctx_len) {                            \
    const SLHDSA_PARAMS *params = params_fn();                                \
    if (!slh_dsa_prehash_sign(params, sig, slh_dsa_signature_bytes(params),   \
                              private_key, slh_dsa_private_key_bytes(params), \
                              hash_nid, message, message_len, ctx,            \
                              ctx_len)) {                                     \
      return 0;                                                               \
    }                                                                         \
    *sig_len = slh_dsa_signature_bytes(params);                               \
    return 1;                                                                 \
  }                                                                           \
                                                                              \
  static int name##_verify_message(const uint8_t *public_key,                 \
                                   const uint8_t *sig, size_t sig_len,        \
                                   const uint8_t *message,                    \
                                   size_t message_len, const uint8_t *ctx,    \
                                   size_t ctx_len) {                          \
    const SLHDSA_PARAMS *params = params_fn();                                \
    return slh_dsa_prehash_verify(params, sig, sig_len, public_key,           \
                                  slh_dsa_public_key_bytes(params), hash_nid, \
                                  message, message_len, ctx, ctx_len);        \
  }                                                                           \
                                                                              \
  static int name##_sign_digest(const uint8_t *private_key, uint8_t *sig,     \
                                size_t *sig_len, const uint8_t *digest,       \
                                size_t digest_len, const uint8_t *ctx,        \
                                size_t ctx_len) {                             \
    const SLHDSA_PARAMS *params = params_fn();                                \
    if (!slh_dsa_prehash_sign_digest(                                         \
            params, sig, slh_dsa_signature_bytes(params), private_key,        \
            slh_dsa_private_key_bytes(params), hash_nid, digest, digest_len,  \
            ctx, ctx_len)) {                                                  \
      return 0;                                                               \
    }                                                                         \
    *sig_len = slh_dsa_signature_bytes(params);                               \
    return 1;                                                                 \
  }                                                                           \
                                                                              \
  static int name##_verify_digest(const uint8_t *public_key,                  \
                                  const uint8_t *sig, size_t sig_len,         \
                                  const uint8_t *digest, size_t digest_len,   \
                                  const uint8_t *ctx, size_t ctx_len) {       \
    const SLHDSA_PARAMS *params = params_fn();                                \
    return slh_dsa_prehash_verify_digest(                                     \
        params, sig, sig_len, public_key, slh_dsa_public_key_bytes(params),   \
        hash_nid, digest, digest_len, ctx, ctx_len);                          \
  }

SLHDSA_PURE_FUNCTIONS(slh_dsa_shake_128s, slh_dsa_shake_128s_params)
SLHDSA_PURE_FUNCTIONS(slh_dsa_shake_192s, slh_dsa_shake_192s_params)
SLHDSA_PURE_FUNCTIONS(slh_dsa_shake_256s, slh_dsa_shake_256s_params)
SLHDSA_HASH_FUNCTIONS(hash_slh_dsa_shake_128s, slh_dsa_shake_128s_params,
                      NID_shake128)
SLHDSA_HASH_FUNCTIONS(hash_slh_dsa_shake_192s, slh_dsa_shake_192s_params,
                      NID_shake256)
SLHDSA_HASH_FUNCTIONS(hash_slh_dsa_shake_256s, slh_dsa_shake_256s_params,
                      NID_shake256)

// SLHDSA_SET_KEY_METHODS sets the key functions of |name| in |out|.
#define SLHDSA_SET_KEY_METHODS(out, name)                       \
  do {                                                          \
    (out)->pqdsa_keygen = name##_keypair;                       \
    (out)->pqdsa_keygen_internal = name##_keypair_internal;     \
    (out)->pqdsa_sign_message = name##_sign_message;            \
    (out)->pqdsa_verify_message = name##_verify_message;        \
    (out)->pqdsa_pack_pk_from_sk = name##_pack_pk_from_sk;      \
    (out)->pqdsa_check_private_key = name##_check_private_key;  \
  } while (0)

// Pure SLH-DSA has no digest mode, so |EVP_PKEY_sign| and |EVP_PKEY_verify|
// are not supported.
DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_slh_dsa_shake_128s_method) {
  SLHDSA_SET_KEY_METHODS(out, slh_dsa_shake_128s);
}

DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_slh_dsa_shake_192s_method) {
  SLHDSA_SET_KEY_METHODS(out, slh_dsa_shake_192s);
}

DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_slh_dsa_shake_256s_method) {
  SLHDSA_SET_KEY_METHODS(out, slh_dsa_shake_256s);
}

DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_hash_slh_dsa_shake_128s_method) {
  SLHDSA_SET_KEY_METHODS(out, hash_slh_dsa_shake_128s);
  out->pqdsa_sign_with_context = hash_slh_dsa_shake_128s_sign_digest;
  out->pqdsa_verify_with_context = hash_slh_dsa_shake_128s_verify_digest;
}

DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_hash_slh_dsa_shake_192s_method) {
  SLHDSA_SET_KEY_METHODS(out, hash_slh_dsa_shake_192s);
  out->pqdsa_sign_with_context = hash_slh_dsa_shake_192s_sign_digest;
  out->pqdsa_verify_with_context = hash_slh_dsa_shake_192s_verify_digest;
}

DEFINE_LOCAL_DATA(PQDSA_METHOD, sig_hash_slh_dsa_shake_256s_method) {
  SLHDSA_SET_KEY_METHODS(out, hash_slh_dsa_shake_256s);
  out->pqdsa_sign_with_context = hash_slh_dsa_shake_256s_sign_digest;
  out->pqdsa_verify_with_context = hash_slh_dsa_shake_256s_verify_digest;
}

// SLHDSA_SET_PQDSA sets the |PQDSA| fields of the SLH-DSA or HashSLH-DSA
// algorithm |nid_|, whose parameter set is SLH-DSA-|set|. |hash_nid| and
// |digest_len_| are the pre-hash function and its output length, or
// |NID_undef| and zero for pure SLH-DSA.
#define SLHDSA_SET_PQDSA(out, nid_, oid_, comment_, set, hash_nid,        \
                         digest_len_, method_)                            \
  do {                                                                    \
    (out)->nid = (nid_);                                                  \
    (out)->oid = (oid_);                                                  \
    (out)->oid_len = sizeof(oid_);                                        \
    (out)->comment = (comment_);                                          \
    (out)->public_key_len = SLHDSA_##set##_PUBLIC_KEY_BYTES;              \
    (out)->private_key_len = SLHDSA_##set##_PRIVATE_KEY_BYTES;            \
    (out)->signature_len = SLHDSA_##set##_SIGNATURE_BYTES;                \
    (out)->keygen_seed_len = SLHDSA_##set##_SEED_BYTES;                   \
    /* The additional randomness, opt_rand, is n bytes. */                \
    (out)->sign_seed_len = SLHDSA_##set##_PUBLIC_KEY_BYTES / 2;           \
    (out)->digest_len = (digest_len_);                                    \
    (out)->method = (method_);                                            \
    (out)->private_key_format = PQDSA_PRIVATE_KEY_RAW;                    \
    (out)->prehash_nid = (hash_nid);                                      \
  } while (0)

DEFINE_LOCAL_DATA(PQDSA, sig_slh_dsa_shake_128s) {
  SLHDSA_SET_PQDSA(out, NID_SLH_DSA_SHAKE_128s, kOIDSLHDSASHAKE128s,
                   "SLH-DSA-SHAKE-128s", SHAKE_128S, NID_undef, 0,
                   sig_slh_dsa_shake_128s_method());
}

DEFINE_LOCAL_DATA(PQDSA, sig_slh_dsa_shake_192s) {
  SLHDSA_SET_PQDSA(out, NID_SLH_DSA_SHAKE_192s, kOIDSLHDSASHAKE192s,
                   "SLH-DSA-SHAKE-192s", SHAKE_192S, NID_undef, 0,
                   sig_slh_dsa_shake_192s_method());
}

DEFINE_LOCAL_DATA(PQDSA, sig_slh_dsa_shake_256s) {
  SLHDSA_SET_PQDSA(out, NID_SLH_DSA_SHAKE_256s, kOIDSLHDSASHAKE256s,
                   "SLH-DSA-SHAKE-256s", SHAKE_256S, NID_undef, 0,
                   sig_slh_dsa_shake_256s_method());
}

// The digests are SHAKE128(M, 256) and SHAKE256(M, 512) (FIPS 205,
// Section 10.2.2).
DEFINE_LOCAL_DATA(PQDSA, sig_hash_slh_dsa_shake_128s) {
  SLHDSA_SET_PQDSA(out, NID_SLH_DSA_SHAKE_128s_WITH_SHAKE128,
                   kOIDHashSLHDSASHAKE128s, "SLH-DSA-SHAKE-128s-WITH-SHAKE128",
                   SHAKE_128S, NID_shake128, 32,
                   sig_hash_slh_dsa_shake_128s_method());
}

DEFINE_LOCAL_DATA(PQDSA, sig_hash_slh_dsa_shake_192s) {
  SLHDSA_SET_PQDSA(out, NID_SLH_DSA_SHAKE_192s_WITH_SHAKE256,
                   kOIDHashSLHDSASHAKE192s, "SLH-DSA-SHAKE-192s-WITH-SHAKE256",
                   SHAKE_192S, NID_shake256, 64,
                   sig_hash_slh_dsa_shake_192s_method());
}

DEFINE_LOCAL_DATA(PQDSA, sig_hash_slh_dsa_shake_256s) {
  SLHDSA_SET_PQDSA(out, NID_SLH_DSA_SHAKE_256s_WITH_SHAKE256,
                   kOIDHashSLHDSASHAKE256s, "SLH-DSA-SHAKE-256s-WITH-SHAKE256",
                   SHAKE_256S, NID_shake256, 64,
                   sig_hash_slh_dsa_shake_256s_method());
}

const PQDSA *PQDSA_find_dsa_by_nid(int nid) {
  switch (nid) {
    case NID_MLDSA44:
      return sig_ml_dsa_44();
    case NID_MLDSA65:
      return sig_ml_dsa_65();
    case NID_MLDSA87:
      return sig_ml_dsa_87();
    case NID_SLH_DSA_SHAKE_128s:
      return sig_slh_dsa_shake_128s();
    case NID_SLH_DSA_SHAKE_192s:
      return sig_slh_dsa_shake_192s();
    case NID_SLH_DSA_SHAKE_256s:
      return sig_slh_dsa_shake_256s();
    case NID_SLH_DSA_SHAKE_128s_WITH_SHAKE128:
      return sig_hash_slh_dsa_shake_128s();
    case NID_SLH_DSA_SHAKE_192s_WITH_SHAKE256:
      return sig_hash_slh_dsa_shake_192s();
    case NID_SLH_DSA_SHAKE_256s_WITH_SHAKE256:
      return sig_hash_slh_dsa_shake_256s();
    default:
      return NULL;
  }
}

const EVP_PKEY_ASN1_METHOD *PQDSA_find_asn1_by_nid(int nid) {
  // Every PQDSA algorithm uses |pqdsa_asn1_meth|. This does not switch on
  // |nid|: with the SLH-DSA NIDs, which are not contiguous with ML-DSA's, a
  // switch lets the compiler emit a lookup table of pointers to
  // |pqdsa_asn1_meth|, which is a relocation in the FIPS module.
  if (PQDSA_find_dsa_by_nid(nid) == NULL) {
    return NULL;
  }
  return &pqdsa_asn1_meth;
}
