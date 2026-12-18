// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// Front side: the generic cipher slots, over any algorithm whose row names a
// non-custom AWS-LC EVP_CIPHER.

#include <openssl/core_dispatch.h>
#include <openssl/core_names.h>
#include <openssl/params.h>

#include "boundary.h"
#include "boundary/ciphers.h"
#include "frontend/operations/ciphers/ciphers.h"
#include "frontend/provider.h"
#include "frontend/utils.h"

typedef struct {
  AWSLC_PROV_CTX *provctx;
  const AWSLC_PROV_CIPHER *cipher;
  // AWS-LC's EVP_CIPHER_CTX
  void *state;
  // Set by the first init with a key
  int key_set;
  int fips_approved;
} AWSLC_PROV_CIPHER_CTX;

static const OSSL_PARAM awslc_prov_cipher_gettable[] = {
    OSSL_PARAM_uint(OSSL_CIPHER_PARAM_MODE, NULL),
    OSSL_PARAM_size_t(OSSL_CIPHER_PARAM_KEYLEN, NULL),
    OSSL_PARAM_size_t(OSSL_CIPHER_PARAM_IVLEN, NULL),
    OSSL_PARAM_size_t(OSSL_CIPHER_PARAM_BLOCK_SIZE, NULL),
    OSSL_PARAM_int(OSSL_CIPHER_PARAM_AEAD, NULL),
    OSSL_PARAM_int(OSSL_CIPHER_PARAM_CUSTOM_IV, NULL),
    OSSL_PARAM_int(OSSL_CIPHER_PARAM_CTS, NULL),
    OSSL_PARAM_int(OSSL_CIPHER_PARAM_TLS1_MULTIBLOCK, NULL),
    OSSL_PARAM_int(OSSL_CIPHER_PARAM_HAS_RAND_KEY, NULL),
    OSSL_PARAM_END};

static const OSSL_PARAM awslc_prov_cipher_gettable_ctx[] = {
    OSSL_PARAM_size_t(OSSL_CIPHER_PARAM_KEYLEN, NULL),
    OSSL_PARAM_size_t(OSSL_CIPHER_PARAM_IVLEN, NULL),
    OSSL_PARAM_uint(OSSL_CIPHER_PARAM_PADDING, NULL),
    OSSL_PARAM_octet_string(OSSL_CIPHER_PARAM_IV, NULL, 0),
    OSSL_PARAM_octet_string(OSSL_CIPHER_PARAM_UPDATED_IV, NULL, 0),
    OSSL_PARAM_uint(OSSL_CIPHER_PARAM_NUM, NULL),
    OSSL_PARAM_int(OSSL_CIPHER_PARAM_FIPS_APPROVED_INDICATOR, NULL),
    OSSL_PARAM_END};

static const OSSL_PARAM awslc_prov_cipher_settable_ctx[] = {
    OSSL_PARAM_uint(OSSL_CIPHER_PARAM_PADDING, NULL), OSSL_PARAM_END};

// Refused rather than dropped, because each asks for behavior this
// implementation lacks. libssl sets tls-version and tls-mac-size on every CBC
// record cipher and expects the provider to strip padding and MAC, which
// tls-mac would then read back; num reports the position within a CTR
// keystream block, which AWS-LC does not let a caller set.
static const char *const awslc_prov_cipher_refused_params[] = {
    OSSL_CIPHER_PARAM_TLS_VERSION,
    OSSL_CIPHER_PARAM_TLS_MAC_SIZE,
    OSSL_CIPHER_PARAM_TLS_MAC,
    OSSL_CIPHER_PARAM_NUM,
};

void *awslc_prov_cipher_newctx(void *provctx, const AWSLC_PROV_CIPHER *cipher) {
  AWSLC_PROV_CIPHER_CTX *ctx = NULL;
  AWSLC_PROV_CALL call;

  awslc_prov_call_begin(&call, provctx);
  ctx = awslc_prov_zalloc(sizeof(*ctx));
  if (ctx != NULL) {
    ctx->state = awslc_prov_be_cipher_new(cipher->evp_cipher());
    if (ctx->state == NULL) {
      awslc_prov_clear_free(ctx, sizeof(*ctx));
      ctx = NULL;
    }
  }
  if (!AWSLC_PROV_CALL_END(&call, ctx != NULL, cipher->name)) {
    return NULL;
  }
  ctx->provctx = (AWSLC_PROV_CTX *)provctx;
  ctx->cipher = cipher;
  ctx->fips_approved = awslc_prov_ctx_is_fips(ctx->provctx);
  return ctx;
}

void awslc_prov_cipher_freectx(void *vctx) {
  AWSLC_PROV_CIPHER_CTX *ctx = (AWSLC_PROV_CIPHER_CTX *)vctx;

  if (ctx == NULL) {
    return;
  }
  awslc_prov_be_cipher_free(ctx->state);
  awslc_prov_clear_free(ctx, sizeof(*ctx));
}

void *awslc_prov_cipher_dupctx(void *vctx) {
  const AWSLC_PROV_CIPHER_CTX *ctx = (const AWSLC_PROV_CIPHER_CTX *)vctx;
  AWSLC_PROV_CIPHER_CTX *copy = NULL;
  AWSLC_PROV_CALL call;

  if (ctx == NULL) {
    return NULL;
  }
  awslc_prov_call_begin(&call, ctx->provctx);
  copy = awslc_prov_zalloc(sizeof(*copy));
  if (copy != NULL) {
    *copy = *ctx;
    copy->state = awslc_prov_be_cipher_dup(ctx->state);
  }
  if (!AWSLC_PROV_CALL_END(&call, copy != NULL && copy->state != NULL,
                           ctx->cipher->name)) {
    awslc_prov_cipher_freectx(copy);
    return NULL;
  }
  return copy;
}

int awslc_prov_cipher_get_params(OSSL_PARAM params[],
                                 const AWSLC_PROV_CIPHER *cipher) {
  const void *evp_cipher = cipher->evp_cipher();

  return awslc_prov_param_set_uint(NULL, params, OSSL_CIPHER_PARAM_MODE,
                                   cipher->mode) &&
         awslc_prov_param_set_size_t(
             NULL, params, OSSL_CIPHER_PARAM_KEYLEN,
             awslc_prov_be_cipher_key_length(evp_cipher)) &&
         awslc_prov_param_set_size_t(
             NULL, params, OSSL_CIPHER_PARAM_IVLEN,
             awslc_prov_be_cipher_iv_length(evp_cipher)) &&
         awslc_prov_param_set_size_t(
             NULL, params, OSSL_CIPHER_PARAM_BLOCK_SIZE,
             awslc_prov_be_cipher_block_size(evp_cipher)) &&
         awslc_prov_param_set_int(NULL, params, OSSL_CIPHER_PARAM_AEAD, 0) &&
         awslc_prov_param_set_int(NULL, params, OSSL_CIPHER_PARAM_CUSTOM_IV,
                                  0) &&
         awslc_prov_param_set_int(NULL, params, OSSL_CIPHER_PARAM_CTS, 0) &&
         awslc_prov_param_set_int(NULL, params,
                                  OSSL_CIPHER_PARAM_TLS1_MULTIBLOCK, 0) &&
         awslc_prov_param_set_int(NULL, params, OSSL_CIPHER_PARAM_HAS_RAND_KEY,
                                  0);
}

const OSSL_PARAM *awslc_prov_cipher_gettable_params(void *provctx) {
  (void)provctx;
  return awslc_prov_cipher_gettable;
}

static int awslc_prov_cipher_set_iv_param(const AWSLC_PROV_CIPHER_CTX *ctx,
                                          OSSL_PARAM params[], const char *key,
                                          int updated) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, key);
  const unsigned char *iv = NULL;
  size_t len = 0;

  if (p == NULL) {
    return 1;
  }
  iv = awslc_prov_be_cipher_iv(ctx->state, updated);
  len = awslc_prov_be_cipher_iv_length(ctx->cipher->evp_cipher());
  if (iv == NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER, key);
    return 0;
  }
  // Dispatching on the type, rather than trying each setter, keeps the failed
  // setter's error off the caller's queue.
  if (p->data_type == OSSL_PARAM_OCTET_PTR) {
    return OSSL_PARAM_set_octet_ptr(p, iv, len);
  }
  return awslc_prov_param_set_octet_string(ctx->provctx, params, key, iv, len);
}

int awslc_prov_cipher_get_ctx_params(void *vctx, OSSL_PARAM params[]) {
  AWSLC_PROV_CIPHER_CTX *ctx = (AWSLC_PROV_CIPHER_CTX *)vctx;
  const void *evp_cipher = NULL;

  if (ctx == NULL) {
    return 0;
  }
  evp_cipher = ctx->cipher->evp_cipher();
  return awslc_prov_param_set_size_t(
             ctx->provctx, params, OSSL_CIPHER_PARAM_KEYLEN,
             awslc_prov_be_cipher_key_length(evp_cipher)) &&
         awslc_prov_param_set_size_t(
             ctx->provctx, params, OSSL_CIPHER_PARAM_IVLEN,
             awslc_prov_be_cipher_iv_length(evp_cipher)) &&
         awslc_prov_param_set_uint(ctx->provctx, params,
                                   OSSL_CIPHER_PARAM_PADDING,
                                   awslc_prov_be_cipher_padding(ctx->state)) &&
         awslc_prov_cipher_set_iv_param(ctx, params, OSSL_CIPHER_PARAM_IV, 0) &&
         awslc_prov_cipher_set_iv_param(ctx, params,
                                        OSSL_CIPHER_PARAM_UPDATED_IV, 1) &&
         awslc_prov_param_set_uint(ctx->provctx, params, OSSL_CIPHER_PARAM_NUM,
                                   awslc_prov_be_cipher_num(ctx->state)) &&
         awslc_prov_param_set_int(ctx->provctx, params,
                                  OSSL_CIPHER_PARAM_FIPS_APPROVED_INDICATOR,
                                  ctx->fips_approved);
}

const OSSL_PARAM *awslc_prov_cipher_gettable_ctx_params(void *vctx,
                                                        void *provctx) {
  (void)vctx;
  (void)provctx;
  return awslc_prov_cipher_gettable_ctx;
}

static int awslc_prov_cipher_refuse_params(const AWSLC_PROV_CIPHER_CTX *ctx,
                                           const OSSL_PARAM params[]) {
  for (size_t i = 0; i < AWSLC_PROV_COUNT(awslc_prov_cipher_refused_params);
       i++) {
    if (OSSL_PARAM_locate_const(params, awslc_prov_cipher_refused_params[i]) !=
        NULL) {
      AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                             awslc_prov_cipher_refused_params[i]);
      return 0;
    }
  }
  return 1;
}

static int awslc_prov_cipher_get_padding(const AWSLC_PROV_CIPHER_CTX *ctx,
                                         const OSSL_PARAM params[],
                                         const OSSL_PARAM **p, int *padding) {
  unsigned int value = 0;

  *p = OSSL_PARAM_locate_const(params, OSSL_CIPHER_PARAM_PADDING);
  if (*p == NULL) {
    return 1;
  }
  if (!OSSL_PARAM_get_uint(*p, &value)) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           (*p)->key);
    return 0;
  }
  *padding = value != 0;
  return 1;
}

int awslc_prov_cipher_set_ctx_params(void *vctx, const OSSL_PARAM params[]) {
  AWSLC_PROV_CIPHER_CTX *ctx = (AWSLC_PROV_CIPHER_CTX *)vctx;
  const OSSL_PARAM *pad_param = NULL;
  int padding = 0;
  AWSLC_PROV_CALL call;

  if (ctx == NULL) {
    return 0;
  }
  if (!awslc_prov_cipher_refuse_params(ctx, params) ||
      !awslc_prov_cipher_get_padding(ctx, params, &pad_param, &padding)) {
    return 0;
  }
  if (pad_param == NULL) {
    return 1;
  }
  awslc_prov_call_begin(&call, ctx->provctx);
  return AWSLC_PROV_CALL_END(
      &call, awslc_prov_be_cipher_set_padding(ctx->state, padding),
      OSSL_CIPHER_PARAM_PADDING);
}

const OSSL_PARAM *awslc_prov_cipher_settable_ctx_params(void *vctx,
                                                        void *provctx) {
  (void)vctx;
  (void)provctx;
  return awslc_prov_cipher_settable_ctx;
}

// libcrypto splits key and IV across init calls and passes NULL for the one it
// is not setting, so a NULL key keeps the key already set.
static int awslc_prov_cipher_init_op(AWSLC_PROV_CIPHER_CTX *ctx,
                                     const unsigned char *key, size_t keylen,
                                     const unsigned char *iv, size_t ivlen,
                                     const OSSL_PARAM params[], int encrypt) {
  const void *evp_cipher = NULL;
  size_t cipher_ivlen = 0;
  const OSSL_PARAM *pad_param = NULL;
  int padding = 0;
  AWSLC_PROV_CALL call;

  if (ctx == NULL) {
    return 0;
  }
  evp_cipher = ctx->cipher->evp_cipher();
  cipher_ivlen = awslc_prov_be_cipher_iv_length(evp_cipher);
  // AWS-LC reads its own lengths from these pointers.
  if (key != NULL && keylen != awslc_prov_be_cipher_key_length(evp_cipher)) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           OSSL_CIPHER_PARAM_KEYLEN);
    return 0;
  }
  if (iv != NULL && cipher_ivlen != 0 && ivlen != cipher_ivlen) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           OSSL_CIPHER_PARAM_IVLEN);
    return 0;
  }

  if (!awslc_prov_cipher_refuse_params(ctx, params) ||
      !awslc_prov_cipher_get_padding(ctx, params, &pad_param, &padding)) {
    return 0;
  }

  awslc_prov_call_begin(&call, ctx->provctx);
  if (!AWSLC_PROV_CALL_END(&call,
                           awslc_prov_be_cipher_init(ctx->state, key, keylen,
                                                     iv, ivlen, encrypt) &&
                               (pad_param == NULL ||
                                awslc_prov_be_cipher_set_padding(ctx->state,
                                                                 padding)),
                           ctx->cipher->name)) {
    return 0;
  }
  if (key != NULL) {
    ctx->key_set = 1;
  }
  ctx->fips_approved = awslc_prov_ctx_is_fips(ctx->provctx);
  return 1;
}

int awslc_prov_cipher_encrypt_init(void *vctx, const unsigned char *key,
                                   size_t keylen, const unsigned char *iv,
                                   size_t ivlen, const OSSL_PARAM params[]) {
  return awslc_prov_cipher_init_op((AWSLC_PROV_CIPHER_CTX *)vctx, key, keylen,
                                   iv, ivlen, params, 1);
}

int awslc_prov_cipher_decrypt_init(void *vctx, const unsigned char *key,
                                   size_t keylen, const unsigned char *iv,
                                   size_t ivlen, const OSSL_PARAM params[]) {
  return awslc_prov_cipher_init_op((AWSLC_PROV_CIPHER_CTX *)vctx, key, keylen,
                                   iv, ivlen, params, 0);
}

// AWS-LC has no notion of a missing key and would run on an unset schedule.
static int awslc_prov_cipher_ready(const AWSLC_PROV_CIPHER_CTX *ctx) {
  if (ctx == NULL) {
    return 0;
  }
  if (!ctx->key_set) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           ctx->cipher->name);
    return 0;
  }
  return 1;
}

// Closes |call| around a backend output call, which reports a short |outsize|
// as |required| bytes past it. Output is published only when this returns 1,
// and only an operation that |finishes| asks AWS-LC for its FIPS verdict.
static int awslc_prov_cipher_call_end(AWSLC_PROV_CIPHER_CTX *ctx,
                                      AWSLC_PROV_CALL *call, int ok,
                                      unsigned char *out, size_t required,
                                      size_t outsize, int finishes) {
  int published = 0;

  if (!ok && required > outsize) {
    (void)AWSLC_PROV_CALL_END(call, 1, NULL);
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_OUTPUT_BUFFER_TOO_SMALL,
                           ctx->cipher->name);
    return 0;
  }
  if (!finishes) {
    published = AWSLC_PROV_CALL_END(call, ok, ctx->cipher->name);
  } else {
    published = AWSLC_PROV_CALL_END_CHECK_APPROVED(
        call, ok, ctx->cipher->name,
        awslc_prov_be_cipher_encrypting(ctx->state)
            ? AWSLC_PROV_ENCRYPT_OPERATION_DESCRIPTION
            : AWSLC_PROV_DECRYPT_OPERATION_DESCRIPTION,
        &ctx->fips_approved);
  }
  if (!published && out != NULL) {
    awslc_prov_cleanse(out, required < outsize ? required : outsize);
  }
  return published;
}

int awslc_prov_cipher_update_op(void *vctx, unsigned char *out, size_t *outl,
                                size_t outsize, const unsigned char *in,
                                size_t inl) {
  AWSLC_PROV_CIPHER_CTX *ctx = (AWSLC_PROV_CIPHER_CTX *)vctx;
  size_t produced = 0;
  AWSLC_PROV_CALL call;

  if (!awslc_prov_cipher_ready(ctx)) {
    return 0;
  }
  if (outl == NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           ctx->cipher->name);
    return 0;
  }
  awslc_prov_call_begin(&call, ctx->provctx);
  int ok =
      awslc_prov_be_cipher_update(ctx->state, out, &produced, outsize, in, inl);
  if (!awslc_prov_cipher_call_end(ctx, &call, ok, out, produced, outsize, 0)) {
    return 0;
  }
  *outl = produced;
  return 1;
}

int awslc_prov_cipher_final_op(void *vctx, unsigned char *out, size_t *outl,
                               size_t outsize) {
  AWSLC_PROV_CIPHER_CTX *ctx = (AWSLC_PROV_CIPHER_CTX *)vctx;
  size_t produced = 0;
  AWSLC_PROV_CALL call;

  if (!awslc_prov_cipher_ready(ctx)) {
    return 0;
  }
  if (outl == NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           ctx->cipher->name);
    return 0;
  }
  awslc_prov_call_begin(&call, ctx->provctx);
  int ok = awslc_prov_be_cipher_final(ctx->state, out, &produced, outsize);
  if (!awslc_prov_cipher_call_end(ctx, &call, ok, out, produced, outsize, 1)) {
    return 0;
  }
  *outl = produced;
  return 1;
}

int awslc_prov_cipher_cipher_op(void *vctx, unsigned char *out, size_t *outl,
                                size_t outsize, const unsigned char *in,
                                size_t inl) {
  AWSLC_PROV_CIPHER_CTX *ctx = (AWSLC_PROV_CIPHER_CTX *)vctx;
  size_t produced = 0;
  AWSLC_PROV_CALL call;

  if (!awslc_prov_cipher_ready(ctx)) {
    return 0;
  }
  if (outl == NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           ctx->cipher->name);
    return 0;
  }
  // The raw pass neither buffers nor pads, and AWS-LC leaves a partial block
  // undefined, so ECB and CBC take only whole blocks.
  size_t block = awslc_prov_be_cipher_block_size(ctx->cipher->evp_cipher());
  if (block > 1 && inl % block != 0) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           ctx->cipher->name);
    return 0;
  }
  awslc_prov_call_begin(&call, ctx->provctx);
  int ok =
      awslc_prov_be_cipher_cipher(ctx->state, out, &produced, outsize, in, inl);
  if (!awslc_prov_cipher_call_end(ctx, &call, ok, out, produced, outsize, 1)) {
    return 0;
  }
  *outl = produced;
  return 1;
}
