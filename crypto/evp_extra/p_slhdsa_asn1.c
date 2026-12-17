// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/evp.h>

#include <openssl/err.h>
#include <openssl/mem.h>

#include "../fipsmodule/evp/internal.h"
#include "../internal.h"
#include "internal.h"

// SLH-DSA (FIPS 205) key methods. SubjectPublicKeyInfo and PKCS #8 encodings
// are not yet supported.

static void slhdsa_free(EVP_PKEY *pkey) {
  SLHDSA_KEY_free(pkey->pkey.slhdsa_key);
  pkey->pkey.slhdsa_key = NULL;
}

// slhdsa_get_raw copies |len| bytes from |in| to |out|, following the
// |EVP_PKEY_get_raw_*_key| conventions.
static int slhdsa_get_raw(const uint8_t *in, size_t len, uint8_t *out,
                          size_t *out_len) {
  if (out == NULL) {
    *out_len = len;
    return 1;
  }
  if (*out_len < len) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_BUFFER_TOO_SMALL);
    return 0;
  }
  OPENSSL_memcpy(out, in, len);
  *out_len = len;
  return 1;
}

static int slhdsa_get_priv_raw(const EVP_PKEY *pkey, uint8_t *out,
                               size_t *out_len) {
  GUARD_PTR(pkey);
  GUARD_PTR(out_len);
  const SLHDSA_KEY *key = pkey->pkey.slhdsa_key;
  if (key == NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_NO_PARAMETERS_SET);
    return 0;
  }
  if (!key->has_private_key) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_NOT_A_PRIVATE_KEY);
    return 0;
  }
  return slhdsa_get_raw(key->private_key,
                        slh_dsa_private_key_bytes(key->params), out, out_len);
}

static int slhdsa_get_pub_raw(const EVP_PKEY *pkey, uint8_t *out,
                              size_t *out_len) {
  GUARD_PTR(pkey);
  GUARD_PTR(out_len);
  const SLHDSA_KEY *key = pkey->pkey.slhdsa_key;
  if (key == NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_NO_PARAMETERS_SET);
    return 0;
  }
  return slhdsa_get_raw(key->public_key, slh_dsa_public_key_bytes(key->params),
                        out, out_len);
}

static int slhdsa_pub_cmp(const EVP_PKEY *a, const EVP_PKEY *b) {
  const SLHDSA_KEY *ka = a->pkey.slhdsa_key;
  const SLHDSA_KEY *kb = b->pkey.slhdsa_key;
  if (ka == NULL || kb == NULL) {
    return -2;
  }
  return ka->nid == kb->nid &&
         OPENSSL_memcmp(ka->public_key, kb->public_key,
                        slh_dsa_public_key_bytes(ka->params)) == 0;
}

static int slhdsa_size(const EVP_PKEY *pkey) {
  if (pkey->pkey.slhdsa_key == NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_NO_PARAMETERS_SET);
    return 0;
  }
  return (int)slh_dsa_signature_bytes(pkey->pkey.slhdsa_key->params);
}

static int slhdsa_bits(const EVP_PKEY *pkey) {
  if (pkey->pkey.slhdsa_key == NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_NO_PARAMETERS_SET);
    return 0;
  }
  return 8 * (int)slh_dsa_public_key_bytes(pkey->pkey.slhdsa_key->params);
}

const EVP_PKEY_ASN1_METHOD slhdsa_asn1_meth = {
    EVP_PKEY_SLHDSA,
    // There is no single OID for SLH-DSA keys; each parameter set has its own.
    {0},
    0,

    "SLH-DSA",
    "AWS-LC SLH-DSA method",

    NULL /* pub_decode */,
    NULL /* pub_encode */,
    slhdsa_pub_cmp,
    NULL /* priv_decode */,
    NULL /* priv_encode */,
    NULL /* priv_encode_v2 */,
    NULL /* set_priv_raw */,
    NULL /* set_pub_raw */,
    slhdsa_get_priv_raw,
    slhdsa_get_pub_raw,
    NULL /* get_priv_seed */,
    NULL /* pkey_opaque */,
    slhdsa_size,
    slhdsa_bits,
    NULL /* param_missing */,
    NULL /* param_copy */,
    NULL /* param_cmp */,
    slhdsa_free,
};
