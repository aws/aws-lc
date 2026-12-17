// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/evp.h>

#include <openssl/digest.h>
#include <openssl/err.h>
#include <openssl/mem.h>

#include "../crypto/internal.h"
#include "../delocate.h"
#include "../slh_dsa/slh_dsa.h"
#include "./internal.h"

// SLH-DSA (FIPS 205) keys.
//
// A key is either a pure SLH-DSA key or, as in RFC 9909, a HashSLH-DSA key that
// is bound to one pre-hash function. Each key is used only in its own mode
// (RFC 9909, Section 8).
//
// |EVP_DigestSign| and |EVP_DigestVerify| are one-shot. They sign the message
// with pure SLH-DSA or, for a HashSLH-DSA key, with HashSLH-DSA.
// |EVP_PKEY_sign| and |EVP_PKEY_verify| take the digest of the message and are
// only supported for HashSLH-DSA keys. All use the signature context string, if
// one is set.

// slhdsa_nid_table maps each SLH-DSA and HashSLH-DSA NID to its parameter set
// and pre-hash function. It is filled in at run time because the FIPS module
// cannot contain relocations: a switch that returns the parameter sets lets
// the compiler emit a static table of pointers.
struct slhdsa_nid_entry {
  int nid;
  int hash_nid;
  const SLHDSA_PARAMS *params;
};

#define SLHDSA_NUM_NIDS 6

struct slhdsa_nid_table {
  struct slhdsa_nid_entry entries[SLHDSA_NUM_NIDS];
};

static void slhdsa_nid_entry_set(struct slhdsa_nid_entry *entry, int nid,
                                 int hash_nid, const SLHDSA_PARAMS *params) {
  entry->nid = nid;
  entry->hash_nid = hash_nid;
  entry->params = params;
}

DEFINE_LOCAL_DATA(struct slhdsa_nid_table, slhdsa_nid_table) {
  slhdsa_nid_entry_set(&out->entries[0], NID_SLH_DSA_SHAKE_128s, NID_undef,
                       slh_dsa_shake_128s_params());
  slhdsa_nid_entry_set(&out->entries[1], NID_SLH_DSA_SHAKE_192s, NID_undef,
                       slh_dsa_shake_192s_params());
  slhdsa_nid_entry_set(&out->entries[2], NID_SLH_DSA_SHAKE_256s, NID_undef,
                       slh_dsa_shake_256s_params());
  slhdsa_nid_entry_set(&out->entries[3], NID_SLH_DSA_SHAKE_128s_WITH_SHAKE128,
                       NID_shake128, slh_dsa_shake_128s_params());
  slhdsa_nid_entry_set(&out->entries[4], NID_SLH_DSA_SHAKE_192s_WITH_SHAKE256,
                       NID_shake256, slh_dsa_shake_192s_params());
  slhdsa_nid_entry_set(&out->entries[5], NID_SLH_DSA_SHAKE_256s_WITH_SHAKE256,
                       NID_shake256, slh_dsa_shake_256s_params());
}

// slh_dsa_params_from_nid returns the parameter set of the SLH-DSA or
// HashSLH-DSA NID |nid| and sets |*out_hash_nid| to its pre-hash function, or
// |NID_undef|. It returns NULL if |nid| is not supported.
static const SLHDSA_PARAMS *slh_dsa_params_from_nid(int nid,
                                                    int *out_hash_nid) {
  const struct slhdsa_nid_table *table = slhdsa_nid_table();
  for (size_t i = 0; i < SLHDSA_NUM_NIDS; i++) {
    if (table->entries[i].nid == nid) {
      *out_hash_nid = table->entries[i].hash_nid;
      return table->entries[i].params;
    }
  }
  *out_hash_nid = NID_undef;
  return NULL;
}

SLHDSA_KEY *SLHDSA_KEY_new(int nid) {
  int hash_nid;
  const SLHDSA_PARAMS *params = slh_dsa_params_from_nid(nid, &hash_nid);
  if (params == NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_UNSUPPORTED_ALGORITHM);
    return NULL;
  }
  SLHDSA_KEY *key = OPENSSL_zalloc(sizeof(SLHDSA_KEY));
  if (key == NULL) {
    return NULL;
  }
  key->nid = nid;
  key->params = params;
  key->hash_nid = hash_nid;
  return key;
}

void SLHDSA_KEY_free(SLHDSA_KEY *key) {
  if (key == NULL) {
    return;
  }
  OPENSSL_cleanse(key, sizeof(*key));
  OPENSSL_free(key);
}

typedef struct {
  // nid is the NID for key generation, or |NID_undef|.
  int nid;
  uint8_t context[SLHDSA_MAX_CONTEXT_BYTES];
  size_t context_len;
} SLHDSA_PKEY_CTX;

static int pkey_slhdsa_init(EVP_PKEY_CTX *ctx) {
  SLHDSA_PKEY_CTX *dctx = OPENSSL_zalloc(sizeof(SLHDSA_PKEY_CTX));
  if (dctx == NULL) {
    return 0;
  }
  dctx->nid = NID_undef;
  ctx->data = dctx;
  return 1;
}

static void pkey_slhdsa_cleanup(EVP_PKEY_CTX *ctx) { OPENSSL_free(ctx->data); }

static int pkey_slhdsa_copy(EVP_PKEY_CTX *dst, EVP_PKEY_CTX *src) {
  const SLHDSA_PKEY_CTX *sctx = src->data;
  GUARD_PTR(sctx);
  if (!pkey_slhdsa_init(dst)) {
    return 0;
  }
  OPENSSL_memcpy(dst->data, sctx, sizeof(SLHDSA_PKEY_CTX));
  return 1;
}

// slhdsa_get_key returns the SLH-DSA key of |ctx|, or NULL if there is none.
static const SLHDSA_KEY *slhdsa_get_key(const EVP_PKEY_CTX *ctx) {
  if (ctx->pkey == NULL || ctx->pkey->type != EVP_PKEY_SLHDSA ||
      ctx->pkey->pkey.slhdsa_key == NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_NO_KEY_SET);
    return NULL;
  }
  return ctx->pkey->pkey.slhdsa_key;
}

// slhdsa_prehash_md returns the pre-hash function of |key|, or NULL for a pure
// SLH-DSA key.
static const EVP_MD *slhdsa_prehash_md(const SLHDSA_KEY *key) {
  switch (key->hash_nid) {
    case NID_shake128:
      return EVP_shake128();
    case NID_shake256:
      return EVP_shake256();
    default:
      return NULL;
  }
}

static int pkey_slhdsa_ctrl(EVP_PKEY_CTX *ctx, int type, int p1, void *p2) {
  GUARD_PTR(ctx);
  SLHDSA_PKEY_CTX *dctx = ctx->data;
  GUARD_PTR(dctx);
  switch (type) {
    case EVP_PKEY_CTRL_MD: {
      // Only a HashSLH-DSA key takes a digest, and only that of its own
      // pre-hash function, so there is nothing to record.
      const SLHDSA_KEY *key = slhdsa_get_key(ctx);
      if (key == NULL) {
        return 0;
      }
      const EVP_MD *md = p2;
      if (md == NULL || md != slhdsa_prehash_md(key)) {
        OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_DIGEST_TYPE);
        return 0;
      }
      return 1;
    }
    case EVP_PKEY_CTRL_GET_MD: {
      GUARD_PTR(p2);
      const SLHDSA_KEY *key = slhdsa_get_key(ctx);
      if (key == NULL) {
        return 0;
      }
      *(const EVP_MD **)p2 = slhdsa_prehash_md(key);
      return 1;
    }
    case EVP_PKEY_CTRL_SIGNING_CONTEXT: {
      const EVP_PKEY_CTX_SIGNATURE_CONTEXT_PARAMS *params = p2;
      if (params == NULL || params->context_len > sizeof(dctx->context) ||
          (params->context_len > 0 && params->context == NULL)) {
        OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_PARAMETERS);
        return 0;
      }
      OPENSSL_cleanse(dctx->context, sizeof(dctx->context));
      if (params->context_len > 0) {
        OPENSSL_memcpy(dctx->context, params->context, params->context_len);
      }
      dctx->context_len = params->context_len;
      return 1;
    }
    case EVP_PKEY_CTRL_GET_SIGNING_CONTEXT: {
      EVP_PKEY_CTX_SIGNATURE_CONTEXT_PARAMS *params = p2;
      GUARD_PTR(params);
      params->context = dctx->context_len > 0 ? dctx->context : NULL;
      params->context_len = dctx->context_len;
      return 1;
    }
    default:
      OPENSSL_PUT_ERROR(EVP, EVP_R_COMMAND_NOT_SUPPORTED);
      return 0;
  }
}

static int pkey_slhdsa_keygen(EVP_PKEY_CTX *ctx, EVP_PKEY *pkey) {
  GUARD_PTR(ctx);
  const SLHDSA_PKEY_CTX *dctx = ctx->data;
  GUARD_PTR(dctx);
  int nid = dctx->nid;
  if (nid == NID_undef) {
    // Fall back to the NID of the context's key, if any.
    if (ctx->pkey == NULL || ctx->pkey->type != EVP_PKEY_SLHDSA ||
        ctx->pkey->pkey.slhdsa_key == NULL) {
      OPENSSL_PUT_ERROR(EVP, EVP_R_NO_PARAMETERS_SET);
      return 0;
    }
    nid = ctx->pkey->pkey.slhdsa_key->nid;
  }

  SLHDSA_KEY *key = SLHDSA_KEY_new(nid);
  if (key == NULL) {
    return 0;
  }
  if (!slh_dsa_keypair(key->params, key->public_key,
                       slh_dsa_public_key_bytes(key->params), key->private_key,
                       slh_dsa_private_key_bytes(key->params))) {
    OPENSSL_PUT_ERROR(EVP, ERR_R_INTERNAL_ERROR);
    SLHDSA_KEY_free(key);
    return 0;
  }
  key->has_private_key = 1;
  if (!EVP_PKEY_assign(pkey, EVP_PKEY_SLHDSA, key)) {
    SLHDSA_KEY_free(key);
    return 0;
  }
  return 1;
}

// slhdsa_check_digest_mode returns one if |key| supports |EVP_PKEY_sign| and
// |EVP_PKEY_verify|, which only HashSLH-DSA keys do.
static int slhdsa_check_digest_mode(const SLHDSA_KEY *key) {
  if (key->hash_nid == NID_undef) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE);
    return 0;
  }
  return 1;
}

// slhdsa_check_digest_len returns one if |in_len| is the output length of the
// pre-hash function of the HashSLH-DSA key |key|.
static int slhdsa_check_digest_len(const SLHDSA_KEY *key, size_t in_len) {
  if (in_len != slh_dsa_prehash_digest_bytes(key->params, key->hash_nid)) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_BUFFER_SIZE);
    return 0;
  }
  return 1;
}

// pkey_slhdsa_sign_generic signs |in|. If |is_digest| is one, |in| is the
// digest of the message and is signed with HashSLH-DSA (FIPS 205,
// Algorithm 23). Otherwise |in| is the message, and is signed with pure
// SLH-DSA (Algorithm 22) or, for a HashSLH-DSA key, with HashSLH-DSA.
static int pkey_slhdsa_sign_generic(EVP_PKEY_CTX *ctx, uint8_t *sig,
                                    size_t *sig_len, const uint8_t *in,
                                    size_t in_len, int is_digest) {
  GUARD_PTR(sig_len);
  const SLHDSA_KEY *key = slhdsa_get_key(ctx);
  if (key == NULL || (is_digest && !slhdsa_check_digest_mode(key))) {
    return 0;
  }
  const size_t sig_bytes = slh_dsa_signature_bytes(key->params);
  if (sig == NULL) {
    *sig_len = sig_bytes;
    return 1;
  }
  if (*sig_len < sig_bytes) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_BUFFER_TOO_SMALL);
    return 0;
  }
  if (!key->has_private_key) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_NOT_A_PRIVATE_KEY);
    return 0;
  }
  if (is_digest && !slhdsa_check_digest_len(key, in_len)) {
    return 0;
  }

  const SLHDSA_PKEY_CTX *dctx = ctx->data;
  const uint8_t *context = dctx->context_len > 0 ? dctx->context : NULL;
  const size_t sk_len = slh_dsa_private_key_bytes(key->params);
  int ok;
  if (is_digest) {
    ok = slh_dsa_prehash_sign_digest(key->params, sig, sig_bytes,
                                     key->private_key, sk_len, key->hash_nid,
                                     in, in_len, context, dctx->context_len);
  } else if (key->hash_nid != NID_undef) {
    ok = slh_dsa_prehash_sign(key->params, sig, sig_bytes, key->private_key,
                              sk_len, key->hash_nid, in, in_len, context,
                              dctx->context_len);
  } else {
    ok = slh_dsa_sign(key->params, sig, sig_bytes, key->private_key, sk_len, in,
                      in_len, context, dctx->context_len);
  }
  if (!ok) {
    OPENSSL_PUT_ERROR(EVP, ERR_R_INTERNAL_ERROR);
    return 0;
  }
  *sig_len = sig_bytes;
  return 1;
}

static int pkey_slhdsa_sign(EVP_PKEY_CTX *ctx, uint8_t *sig, size_t *sig_len,
                            const uint8_t *digest, size_t digest_len) {
  return pkey_slhdsa_sign_generic(ctx, sig, sig_len, digest, digest_len,
                                  /*is_digest=*/1);
}

static int pkey_slhdsa_sign_message(EVP_PKEY_CTX *ctx, uint8_t *sig,
                                    size_t *sig_len, const uint8_t *message,
                                    size_t message_len) {
  return pkey_slhdsa_sign_generic(ctx, sig, sig_len, message, message_len,
                                  /*is_digest=*/0);
}

// pkey_slhdsa_verify_generic verifies |sig| over |in|, as for
// |pkey_slhdsa_sign_generic| (FIPS 205, Algorithms 24 and 25).
static int pkey_slhdsa_verify_generic(EVP_PKEY_CTX *ctx, const uint8_t *sig,
                                      size_t sig_len, const uint8_t *in,
                                      size_t in_len, int is_digest) {
  // An empty signature is invalid, and fails below.
  if (sig == NULL && sig_len != 0) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_MISSING_PARAMETERS);
    return 0;
  }
  const SLHDSA_KEY *key = slhdsa_get_key(ctx);
  if (key == NULL || (is_digest && (!slhdsa_check_digest_mode(key) ||
                                    !slhdsa_check_digest_len(key, in_len)))) {
    return 0;
  }

  const SLHDSA_PKEY_CTX *dctx = ctx->data;
  const uint8_t *context = dctx->context_len > 0 ? dctx->context : NULL;
  const size_t pk_len = slh_dsa_public_key_bytes(key->params);
  int ok;
  if (is_digest) {
    ok = slh_dsa_prehash_verify_digest(key->params, sig, sig_len,
                                       key->public_key, pk_len, key->hash_nid,
                                       in, in_len, context, dctx->context_len);
  } else if (key->hash_nid != NID_undef) {
    ok = slh_dsa_prehash_verify(key->params, sig, sig_len, key->public_key,
                                pk_len, key->hash_nid, in, in_len, context,
                                dctx->context_len);
  } else {
    ok = slh_dsa_verify(key->params, sig, sig_len, key->public_key, pk_len, in,
                        in_len, context, dctx->context_len);
  }
  if (!ok) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_SIGNATURE);
    return 0;
  }
  return 1;
}

static int pkey_slhdsa_verify(EVP_PKEY_CTX *ctx, const uint8_t *sig,
                              size_t sig_len, const uint8_t *digest,
                              size_t digest_len) {
  return pkey_slhdsa_verify_generic(ctx, sig, sig_len, digest, digest_len,
                                    /*is_digest=*/1);
}

static int pkey_slhdsa_verify_message(EVP_PKEY_CTX *ctx, const uint8_t *sig,
                                      size_t sig_len, const uint8_t *message,
                                      size_t message_len) {
  return pkey_slhdsa_verify_generic(ctx, sig, sig_len, message, message_len,
                                    /*is_digest=*/0);
}

int EVP_PKEY_CTX_slhdsa_set_params(EVP_PKEY_CTX *ctx, int nid) {
  if (ctx == NULL || ctx->pmeth == NULL) {
    OPENSSL_PUT_ERROR(EVP, ERR_R_PASSED_NULL_PARAMETER);
    return 0;
  }
  if (ctx->pmeth->pkey_id != EVP_PKEY_SLHDSA) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE);
    return 0;
  }
  if (ctx->data == NULL) {
    OPENSSL_PUT_ERROR(EVP, ERR_R_PASSED_NULL_PARAMETER);
    return 0;
  }
  // The parameter set of a context with a key is that of the key.
  if (ctx->pkey != NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_OPERATION);
    return 0;
  }
  int hash_nid;
  if (slh_dsa_params_from_nid(nid, &hash_nid) == NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_UNSUPPORTED_ALGORITHM);
    return 0;
  }
  SLHDSA_PKEY_CTX *dctx = ctx->data;
  dctx->nid = nid;
  return 1;
}

// slhdsa_new_pkey returns a new |EVP_PKEY| that owns |key|, or NULL on error,
// in which case |key| is freed.
static EVP_PKEY *slhdsa_new_pkey(SLHDSA_KEY *key) {
  EVP_PKEY *ret = EVP_PKEY_new();
  if (ret == NULL || !EVP_PKEY_assign(ret, EVP_PKEY_SLHDSA, key)) {
    EVP_PKEY_free(ret);
    SLHDSA_KEY_free(key);
    return NULL;
  }
  return ret;
}

EVP_PKEY *EVP_PKEY_slhdsa_new_raw_public_key(int nid, const uint8_t *in,
                                             size_t len) {
  if (in == NULL) {
    OPENSSL_PUT_ERROR(EVP, ERR_R_PASSED_NULL_PARAMETER);
    return NULL;
  }
  SLHDSA_KEY *key = SLHDSA_KEY_new(nid);
  if (key == NULL) {
    return NULL;
  }
  if (len != slh_dsa_public_key_bytes(key->params)) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_BUFFER_SIZE);
    SLHDSA_KEY_free(key);
    return NULL;
  }
  OPENSSL_memcpy(key->public_key, in, len);
  return slhdsa_new_pkey(key);
}

EVP_PKEY *EVP_PKEY_slhdsa_new_raw_private_key(int nid, const uint8_t *in,
                                              size_t len) {
  if (in == NULL) {
    OPENSSL_PUT_ERROR(EVP, ERR_R_PASSED_NULL_PARAMETER);
    return NULL;
  }
  SLHDSA_KEY *key = SLHDSA_KEY_new(nid);
  if (key == NULL) {
    return NULL;
  }
  if (len != slh_dsa_private_key_bytes(key->params)) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_BUFFER_SIZE);
    SLHDSA_KEY_free(key);
    return NULL;
  }
  // This checks that PK.root matches SK.seed and PK.seed.
  if (!slh_dsa_public_from_private(key->params, key->public_key,
                                   slh_dsa_public_key_bytes(key->params), in,
                                   len)) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_PRIVATE_KEY);
    SLHDSA_KEY_free(key);
    return NULL;
  }
  OPENSSL_memcpy(key->private_key, in, len);
  key->has_private_key = 1;
  return slhdsa_new_pkey(key);
}

int EVP_PKEY_slhdsa_get_type(const EVP_PKEY *pkey) {
  if (pkey == NULL || pkey->type != EVP_PKEY_SLHDSA ||
      pkey->pkey.slhdsa_key == NULL) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE);
    return NID_undef;
  }
  return pkey->pkey.slhdsa_key->nid;
}

DEFINE_METHOD_FUNCTION(EVP_PKEY_METHOD, EVP_PKEY_slhdsa_pkey_meth) {
  out->pkey_id = EVP_PKEY_SLHDSA;
  out->init = pkey_slhdsa_init;
  out->copy = pkey_slhdsa_copy;
  out->cleanup = pkey_slhdsa_cleanup;
  out->keygen = pkey_slhdsa_keygen;
  out->sign_init = NULL;
  out->sign = pkey_slhdsa_sign;
  out->sign_message = pkey_slhdsa_sign_message;
  out->verify_init = NULL;
  out->verify = pkey_slhdsa_verify;
  out->verify_message = pkey_slhdsa_verify_message;
  out->verify_recover = NULL;
  out->encrypt = NULL;
  out->decrypt = NULL;
  out->derive = NULL;
  out->paramgen = NULL;
  out->ctrl = pkey_slhdsa_ctrl;
  out->ctrl_str = NULL;
  out->keygen_deterministic = NULL;
  out->encapsulate_deterministic = NULL;
  out->encapsulate = NULL;
  out->decapsulate = NULL;
}
