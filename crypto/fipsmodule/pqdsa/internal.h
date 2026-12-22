// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_HEADER_PQDSA_INTERNAL_H
#define AWSLC_HEADER_PQDSA_INTERNAL_H

#include <openssl/base.h>

#if defined(__cplusplus)
extern "C" {
#endif

// PQDSA_METHOD structure and helper functions.
typedef struct {
  int (*pqdsa_keygen)(uint8_t *public_key,
                      uint8_t *private_key,
                      uint8_t *keygen_seed);

  int (*pqdsa_keygen_internal)(uint8_t *public_key,
                             uint8_t *private_key,
                             const uint8_t *seed);

  int (*pqdsa_sign_message)(const uint8_t *private_key,
                            uint8_t *sig,
                            size_t *sig_len,
                            const uint8_t *message,
                            size_t message_len,
                            const uint8_t *ctx_string,
                            size_t ctx_string_len);

  int (*pqdsa_sign)(const uint8_t *private_key,
                          uint8_t *sig,
                          size_t *sig_len,
                          const uint8_t *digest,
                          size_t digest_len);

  int (*pqdsa_verify_message)(const uint8_t *public_key,
                              const uint8_t *sig,
                              size_t sig_len,
                              const uint8_t *message,
                              size_t message_len,
                              const uint8_t *ctx_string,
                              size_t ctx_string_len);

  int (*pqdsa_verify)(const uint8_t *public_key,
                      const uint8_t *sig,
                      size_t sig_len,
                      const uint8_t *digest,
                      size_t digest_len);

  int (*pqdsa_pack_pk_from_sk)(uint8_t *public_key,
                               const uint8_t *private_key);

  // The members below are optional, and NULL for ML-DSA.

  // pqdsa_sign_with_context and pqdsa_verify_with_context, if set, are used
  // by |EVP_PKEY_sign| and |EVP_PKEY_verify| in place of |pqdsa_sign| and
  // |pqdsa_verify|, for algorithms whose digest mode takes the context
  // string, such as HashSLH-DSA (FIPS 205, Algorithms 23 and 25). An algorithm
  // that sets none of the four has no digest mode.
  int (*pqdsa_sign_with_context)(const uint8_t *private_key,
                                 uint8_t *sig,
                                 size_t *sig_len,
                                 const uint8_t *digest,
                                 size_t digest_len,
                                 const uint8_t *ctx_string,
                                 size_t ctx_string_len);

  int (*pqdsa_verify_with_context)(const uint8_t *public_key,
                                   const uint8_t *sig,
                                   size_t sig_len,
                                   const uint8_t *digest,
                                   size_t digest_len,
                                   const uint8_t *ctx_string,
                                   size_t ctx_string_len);

  // pqdsa_check_private_key, if set, checks that |private_key| is consistent.
  // It is run when a raw private key is imported and by |EVP_PKEY_check|, but
  // not when a private key is parsed from PKCS #8.
  int (*pqdsa_check_private_key)(const uint8_t *private_key);
} PQDSA_METHOD;

// PQDSA_PRIVATE_KEY_* select how a PQDSA algorithm's private key is encoded,
// in PKCS #8 and by |EVP_PKEY_pqdsa_new_raw_private_key|.
//
// PQDSA_PRIVATE_KEY_SEED_OR_EXPANDED is ML-DSA's: PKCS #8 holds the CHOICE of
// seed, expanded key, or both (draft-ietf-lamps-dilithium-certificates), and a
// raw private key may be the seed or the expanded key. It is zero, so it is the
// default.
//
// PQDSA_PRIVATE_KEY_RAW is SLH-DSA's (RFC 9909, Section 7): PKCS #8 holds the
// raw private key, and the key has no seed form, so |EVP_PKEY_get_private_seed|
// fails and a raw private key must be the full private key.
#define PQDSA_PRIVATE_KEY_SEED_OR_EXPANDED 0
#define PQDSA_PRIVATE_KEY_RAW 1

// PQDSA structure and helper functions.
typedef struct {
  int nid;
  const uint8_t *oid;
  uint8_t oid_len;
  const char *comment;
  size_t public_key_len;
  size_t private_key_len;
  size_t signature_len;
  size_t keygen_seed_len;
  size_t sign_seed_len;
  size_t digest_len;
  const PQDSA_METHOD *method;
  // The members below default to zero, which is ML-DSA's behaviour.
  //
  // private_key_format is one of the |PQDSA_PRIVATE_KEY_*| values.
  int private_key_format;
  // prehash_nid is the pre-hash function of a HashSLH-DSA algorithm, which
  // |EVP_PKEY_CTX_set_signature_md| accepts and
  // |EVP_PKEY_CTX_get_signature_md| returns. It is |NID_undef| for other
  // algorithms, which take no digest.
  int prehash_nid;
} PQDSA;

// PQDSA_KEY structure and helper functions.
struct pqdsa_key_st {
  const PQDSA *pqdsa;
  uint8_t *public_key;
  uint8_t *private_key;
  uint8_t *seed;
};

int PQDSA_KEY_init(PQDSA_KEY *key, const PQDSA *pqdsa);
const PQDSA * PQDSA_find_dsa_by_nid(int nid);
const EVP_PKEY_ASN1_METHOD *PQDSA_find_asn1_by_nid(int nid);
const PQDSA *PQDSA_KEY_get0_dsa(PQDSA_KEY* key);
PQDSA_KEY *PQDSA_KEY_new(void);
void PQDSA_KEY_free(PQDSA_KEY *key);
int EVP_PKEY_pqdsa_set_params(EVP_PKEY *pkey, int nid);

int PQDSA_KEY_set_raw_keypair_from_seed(PQDSA_KEY *key, CBS *in);
int PQDSA_KEY_set_raw_keypair_from_both(PQDSA_KEY *key, CBS *seed, CBS *expanded_key);
int PQDSA_KEY_set_raw_public_key(PQDSA_KEY *key, CBS *in);
int PQDSA_KEY_set_raw_private_key(PQDSA_KEY *key, CBS *in);
#if defined(__cplusplus)
}  // extern C
#endif

#endif // AWSLC_HEADER_DSA_TEST_INTERNAL_H
