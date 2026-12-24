// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/bytestring.h>
#include <openssl/crypto.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/experimental/kem_deterministic_api.h>
#include <openssl/mem.h>
#include <openssl/nid.h>
#include <openssl/obj.h>

#include "boundary/operations/mlkem.h"

static int awslc_prov_mlkem_nid(AWSLC_PROV_MLKEM_VARIANT variant) {
  switch (variant) {
    case AWSLC_PROV_MLKEM_512:
      return NID_MLKEM512;
    case AWSLC_PROV_MLKEM_768:
      return NID_MLKEM768;
    case AWSLC_PROV_MLKEM_1024:
      return NID_MLKEM1024;
    case AWSLC_PROV_MLKEM_VARIANT_COUNT:
      break;
  }
  return NID_undef;
}

// A KEM context for |variant| with no key, or NULL.
static EVP_PKEY_CTX *awslc_prov_mlkem_ctx(AWSLC_PROV_MLKEM_VARIANT variant) {
  const int nid = awslc_prov_mlkem_nid(variant);
  EVP_PKEY_CTX *ctx = NULL;

  if (nid == NID_undef) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_UNSUPPORTED_ALGORITHM);
    return NULL;
  }
  ctx = EVP_PKEY_CTX_new_id(EVP_PKEY_KEM, NULL);
  if (ctx == NULL || !EVP_PKEY_CTX_kem_set_params(ctx, nid)) {
    EVP_PKEY_CTX_free(ctx);
    return NULL;
  }
  return ctx;
}

size_t awslc_prov_be_mlkem_ciphertext_len(AWSLC_PROV_MLKEM_VARIANT variant) {
  EVP_PKEY_CTX *ctx = awslc_prov_mlkem_ctx(variant);
  size_t ciphertext_len = 0;
  size_t shared_secret_len = 0;

  if (ctx == NULL || !EVP_PKEY_encapsulate(ctx, NULL, &ciphertext_len, NULL,
                                           &shared_secret_len)) {
    ciphertext_len = 0;
  }
  EVP_PKEY_CTX_free(ctx);
  return ciphertext_len;
}

void *awslc_prov_be_mlkem_new_private(AWSLC_PROV_MLKEM_VARIANT variant,
                                      const unsigned char *seed,
                                      size_t seed_len,
                                      const unsigned char *priv,
                                      size_t priv_len) {
  const int nid = awslc_prov_mlkem_nid(variant);
  CBB cbb, info, algorithm, key, both, field;
  uint8_t *der = NULL;
  size_t der_len = 0;
  EVP_PKEY *pkey = NULL;

  if (nid == NID_undef || (seed == NULL && priv == NULL)) {
    OPENSSL_PUT_ERROR(EVP, ERR_R_PASSED_NULL_PARAMETER);
    return NULL;
  }
  if (!CBB_init(&cbb, 0)) {
    return NULL;
  }
  // RFC 5208 PrivateKeyInfo whose privateKey holds, per RFC 9935 section 6:
  //
  //   ML-KEM-PrivateKey ::= CHOICE {
  //     seed         [0] IMPLICIT OCTET STRING (SIZE (64)),
  //     expandedKey  OCTET STRING,
  //     both         SEQUENCE {
  //                    seed         OCTET STRING (SIZE (64)),
  //                    expandedKey  OCTET STRING } }
  //
  // The AlgorithmIdentifier is the variant's OID with parameters absent.
  int ok = CBB_add_asn1(&cbb, &info, CBS_ASN1_SEQUENCE) &&
           CBB_add_asn1_uint64(&info, 0) &&
           CBB_add_asn1(&info, &algorithm, CBS_ASN1_SEQUENCE) &&
           OBJ_nid2cbb(&algorithm, nid) &&
           CBB_add_asn1(&info, &key, CBS_ASN1_OCTETSTRING);
  if (ok && seed != NULL && priv != NULL) {
    ok = CBB_add_asn1(&key, &both, CBS_ASN1_SEQUENCE) &&
         CBB_add_asn1_octet_string(&both, seed, seed_len) &&
         CBB_add_asn1_octet_string(&both, priv, priv_len);
  } else if (ok && seed != NULL) {
    ok = CBB_add_asn1(&key, &field, CBS_ASN1_CONTEXT_SPECIFIC | 0) &&
         CBB_add_bytes(&field, seed, seed_len);
  } else if (ok) {
    ok = CBB_add_asn1_octet_string(&key, priv, priv_len);
  }
  ok = ok && CBB_finish(&cbb, &der, &der_len);
  if (!ok) {
    CBB_cleanup(&cbb);
    return NULL;
  }

  CBS cbs;
  CBS_init(&cbs, der, der_len);
  pkey = EVP_parse_private_key(&cbs);
  OPENSSL_cleanse(der, der_len);
  OPENSSL_free(der);
  return pkey;
}

void *awslc_prov_be_mlkem_new_public(AWSLC_PROV_MLKEM_VARIANT variant,
                                     const unsigned char *pub, size_t pub_len) {
  const int nid = awslc_prov_mlkem_nid(variant);

  if (nid == NID_undef) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_UNSUPPORTED_ALGORITHM);
    return NULL;
  }
  // AWS-LC's constructor checks only the length; the public check runs the
  // FIPS 203 section 7.2 modulus check.
  EVP_PKEY *pkey = EVP_PKEY_kem_new_raw_public_key(nid, pub, pub_len);
  if (pkey != NULL && !awslc_prov_be_mlkem_check(pkey, 0)) {
    EVP_PKEY_free(pkey);
    return NULL;
  }
  return pkey;
}

void *awslc_prov_be_mlkem_new_public_copy(const void *key) {
  const EVP_PKEY *pkey = (const EVP_PKEY *)key;
  uint8_t *pub = NULL;
  size_t pub_len = 0;
  EVP_PKEY *copy = NULL;

  if (pkey == NULL || !EVP_PKEY_get_raw_public_key(pkey, NULL, &pub_len)) {
    return NULL;
  }
  pub = OPENSSL_malloc(pub_len);
  if (pub != NULL && EVP_PKEY_get_raw_public_key(pkey, pub, &pub_len)) {
    copy = EVP_PKEY_kem_new_raw_public_key(EVP_PKEY_kem_get_type(pkey), pub,
                                           pub_len);
  }
  OPENSSL_free(pub);
  return copy;
}

void *awslc_prov_be_mlkem_generate(AWSLC_PROV_MLKEM_VARIANT variant,
                                   const unsigned char *seed, size_t seed_len) {
  EVP_PKEY_CTX *ctx = awslc_prov_mlkem_ctx(variant);
  EVP_PKEY *pkey = NULL;
  int ok = ctx != NULL && EVP_PKEY_keygen_init(ctx);

  if (ok && seed != NULL) {
    ok = EVP_PKEY_keygen_deterministic(ctx, &pkey, seed, &seed_len);
  } else if (ok) {
    ok = EVP_PKEY_keygen(ctx, &pkey);
  }
  EVP_PKEY_CTX_free(ctx);
  if (!ok) {
    EVP_PKEY_free(pkey);
    return NULL;
  }
  return pkey;
}

void awslc_prov_be_mlkem_free(void *key) { EVP_PKEY_free((EVP_PKEY *)key); }

int awslc_prov_be_mlkem_up_ref(void *key) {
  return key != NULL && EVP_PKEY_up_ref((EVP_PKEY *)key);
}

int awslc_prov_be_mlkem_has_seed(const void *key) {
  size_t len = 0;
  int has = 0;

  if (key == NULL) {
    return 0;
  }
  // A seedless key answers with an error, which is no failure here.
  ERR_set_mark();
  has = EVP_PKEY_get_private_seed((const EVP_PKEY *)key, NULL, &len);
  ERR_pop_to_mark();
  return has;
}

int awslc_prov_be_mlkem_get_public(const void *key, unsigned char *out,
                                   size_t out_size, size_t *out_len) {
  if (key == NULL || out_len == NULL) {
    return 0;
  }
  // AWS-LC reads the output size from |*out_len|.
  *out_len = out_size;
  return EVP_PKEY_get_raw_public_key((const EVP_PKEY *)key, out, out_len);
}

int awslc_prov_be_mlkem_get_private(const void *key, unsigned char *out,
                                    size_t out_size, size_t *out_len) {
  if (key == NULL || out_len == NULL) {
    return 0;
  }
  // AWS-LC reads the output size from |*out_len|.
  *out_len = out_size;
  return EVP_PKEY_get_raw_private_key((const EVP_PKEY *)key, out, out_len);
}

int awslc_prov_be_mlkem_get_seed(const void *key, unsigned char *out,
                                 size_t out_size, size_t *out_len) {
  if (key == NULL || out_len == NULL) {
    return 0;
  }
  // AWS-LC reads the output size from |*out_len|.
  *out_len = out_size;
  return EVP_PKEY_get_private_seed((const EVP_PKEY *)key, out, out_len);
}

int awslc_prov_be_mlkem_public_key_matches(const void *key,
                                           const unsigned char *pub,
                                           size_t pub_len) {
  uint8_t *own = NULL;
  size_t own_len = 0;
  int same = 0;

  if (key == NULL || pub == NULL ||
      !awslc_prov_be_mlkem_get_public(key, NULL, 0, &own_len)) {
    return 0;
  }
  if (own_len != pub_len) {
    return 0;
  }
  own = OPENSSL_malloc(own_len);
  same = own != NULL &&
         awslc_prov_be_mlkem_get_public(key, own, own_len, &own_len) &&
         CRYPTO_memcmp(own, pub, pub_len) == 0;
  OPENSSL_free(own);
  return same;
}

int awslc_prov_be_mlkem_public_equal(const void *a, const void *b) {
  return a != NULL && b != NULL &&
         EVP_PKEY_cmp((const EVP_PKEY *)a, (const EVP_PKEY *)b) == 1;
}

int awslc_prov_be_mlkem_check(const void *key, int include_private) {
  EVP_PKEY_CTX *ctx = NULL;
  int ok = 0;

  if (key == NULL) {
    return 0;
  }
  ctx = EVP_PKEY_CTX_new((EVP_PKEY *)key, NULL);
  if (ctx != NULL) {
    ok = include_private ? EVP_PKEY_check(ctx) : EVP_PKEY_public_check(ctx);
  }
  EVP_PKEY_CTX_free(ctx);
  return ok == 1;
}
