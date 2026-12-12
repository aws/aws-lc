// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// Front side: the ML-KEM KEM's dispatch slots, over keydata from any of the
// ML-KEM key managers.

#include <openssl/core_dispatch.h>
#include <openssl/core_names.h>
#include <openssl/params.h>

#include "boundary.h"
#include "boundary/operations/mlkem.h"
#include "frontend/operations/mlkem.h"
#include "frontend/provider.h"
#include "frontend/utils.h"

#define AWSLC_PROV_MLKEM_KEM_NAME "ML-KEM"

typedef enum {
  AWSLC_PROV_MLKEM_KEM_NONE = 0,
  AWSLC_PROV_MLKEM_KEM_ENCAPSULATE,
  AWSLC_PROV_MLKEM_KEM_DECAPSULATE,
} AWSLC_PROV_MLKEM_KEM_OPERATION;

typedef struct {
  AWSLC_PROV_CTX *provctx;
  // An AWS-LC EVP_PKEY this context holds its own reference to.
  void *pkey;
  const char *name;
  AWSLC_PROV_MLKEM_KEM_OPERATION operation;
  // Set at init and cleared by any unapproved operation.
  int fips_approved;
} AWSLC_PROV_MLKEM_KEM_CTX;

// The encapsulation randomness is AWS-LC's alone, so OSSL_KEM_PARAM_IKME is
// not settable.
static const OSSL_PARAM awslc_prov_mlkem_kem_settable[] = {OSSL_PARAM_END};

static const OSSL_PARAM awslc_prov_mlkem_kem_gettable[] = {
    OSSL_PARAM_int(OSSL_KEM_PARAM_FIPS_APPROVED_INDICATOR, NULL),
    OSSL_PARAM_END};

static OSSL_FUNC_kem_newctx_fn awslc_prov_mlkem_kem_newctx;
static OSSL_FUNC_kem_freectx_fn awslc_prov_mlkem_kem_freectx;
static OSSL_FUNC_kem_encapsulate_init_fn awslc_prov_mlkem_kem_encapsulate_init;
static OSSL_FUNC_kem_encapsulate_fn awslc_prov_mlkem_kem_encapsulate;
static OSSL_FUNC_kem_decapsulate_init_fn awslc_prov_mlkem_kem_decapsulate_init;
static OSSL_FUNC_kem_decapsulate_fn awslc_prov_mlkem_kem_decapsulate;
static OSSL_FUNC_kem_set_ctx_params_fn awslc_prov_mlkem_kem_set_ctx_params;
static OSSL_FUNC_kem_settable_ctx_params_fn
    awslc_prov_mlkem_kem_settable_ctx_params;
static OSSL_FUNC_kem_get_ctx_params_fn awslc_prov_mlkem_kem_get_ctx_params;
static OSSL_FUNC_kem_gettable_ctx_params_fn
    awslc_prov_mlkem_kem_gettable_ctx_params;

static void *awslc_prov_mlkem_kem_newctx(void *provctx) {
  AWSLC_PROV_MLKEM_KEM_CTX *ctx = NULL;
  AWSLC_PROV_CALL call;

  awslc_prov_call_begin(&call, provctx);
  ctx = awslc_prov_zalloc(sizeof(*ctx));
  if (!AWSLC_PROV_CALL_END(&call, ctx != NULL, AWSLC_PROV_MLKEM_KEM_NAME)) {
    return NULL;
  }
  ctx->provctx = (AWSLC_PROV_CTX *)provctx;
  ctx->name = AWSLC_PROV_MLKEM_KEM_NAME;
  return ctx;
}

static void awslc_prov_mlkem_kem_freectx(void *vctx) {
  AWSLC_PROV_MLKEM_KEM_CTX *ctx = (AWSLC_PROV_MLKEM_KEM_CTX *)vctx;

  if (ctx == NULL) {
    return;
  }
  awslc_prov_be_mlkem_free(ctx->pkey);
  awslc_prov_clear_free(ctx, sizeof(*ctx));
}

static int awslc_prov_mlkem_kem_set_ctx_params(void *vctx,
                                               const OSSL_PARAM params[]) {
  const AWSLC_PROV_MLKEM_KEM_CTX *ctx = (const AWSLC_PROV_MLKEM_KEM_CTX *)vctx;

  if (ctx == NULL) {
    return 0;
  }
  // Refused, not ignored: AWS-LC always draws its own encapsulation randomness.
  if (ctx->operation == AWSLC_PROV_MLKEM_KEM_ENCAPSULATE &&
      OSSL_PARAM_locate_const(params, OSSL_KEM_PARAM_IKME) != NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           OSSL_KEM_PARAM_IKME);
    return 0;
  }
  return 1;
}

static int awslc_prov_mlkem_kem_init(void *vctx, void *keydata,
                                     const OSSL_PARAM params[],
                                     AWSLC_PROV_MLKEM_KEM_OPERATION operation) {
  AWSLC_PROV_MLKEM_KEM_CTX *ctx = (AWSLC_PROV_MLKEM_KEM_CTX *)vctx;
  const AWSLC_PROV_MLKEM_KEY *key = (const AWSLC_PROV_MLKEM_KEY *)keydata;
  AWSLC_PROV_CALL call;

  if (ctx == NULL) {
    return 0;
  }
  if (key == NULL || key->pkey == NULL ||
      (operation == AWSLC_PROV_MLKEM_KEM_DECAPSULATE && !key->has_private)) {
    AWSLC_PROV_ERROR_RAISE(
        ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
        key == NULL ? ctx->name : awslc_prov_mlkem_name(key->variant));
    return 0;
  }
  awslc_prov_call_begin(&call, ctx->provctx);
  const int ok = awslc_prov_be_mlkem_up_ref(key->pkey);
  if (!AWSLC_PROV_CALL_END(&call, ok, awslc_prov_mlkem_name(key->variant))) {
    return 0;
  }
  awslc_prov_be_mlkem_free(ctx->pkey);
  ctx->pkey = key->pkey;
  ctx->name = awslc_prov_mlkem_name(key->variant);
  ctx->operation = operation;
  ctx->fips_approved = awslc_prov_ctx_is_fips(ctx->provctx);
  return awslc_prov_mlkem_kem_set_ctx_params(ctx, params);
}

static int awslc_prov_mlkem_kem_encapsulate_init(void *vctx, void *keydata,
                                                 const OSSL_PARAM params[]) {
  return awslc_prov_mlkem_kem_init(vctx, keydata, params,
                                   AWSLC_PROV_MLKEM_KEM_ENCAPSULATE);
}

static int awslc_prov_mlkem_kem_decapsulate_init(void *vctx, void *keydata,
                                                 const OSSL_PARAM params[]) {
  return awslc_prov_mlkem_kem_init(vctx, keydata, params,
                                   AWSLC_PROV_MLKEM_KEM_DECAPSULATE);
}

static int awslc_prov_mlkem_kem_ready(
    const AWSLC_PROV_MLKEM_KEM_CTX *ctx,
    AWSLC_PROV_MLKEM_KEM_OPERATION operation) {
  if (ctx == NULL) {
    return 0;
  }
  if (ctx->operation != operation || ctx->pkey == NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           ctx->name);
    return 0;
  }
  return 1;
}

// A NULL |out| asks for the sizes, either of which may then be NULL.
static int awslc_prov_mlkem_kem_encapsulate(void *vctx, unsigned char *out,
                                            size_t *outlen,
                                            unsigned char *secret,
                                            size_t *secretlen) {
  AWSLC_PROV_MLKEM_KEM_CTX *ctx = (AWSLC_PROV_MLKEM_KEM_CTX *)vctx;
  AWSLC_PROV_CALL call;

  if (!awslc_prov_mlkem_kem_ready(ctx, AWSLC_PROV_MLKEM_KEM_ENCAPSULATE)) {
    return 0;
  }
  if (out == NULL) {
    size_t ciphertext_len = 0;
    size_t shared_secret_len = 0;

    if (outlen == NULL && secretlen == NULL) {
      AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                             ctx->name);
      return 0;
    }
    awslc_prov_call_begin(&call, ctx->provctx);
    const int ok = awslc_prov_be_mlkem_encapsulate(
        ctx->pkey, NULL, &ciphertext_len, NULL, &shared_secret_len);
    if (!AWSLC_PROV_CALL_END(&call, ok, ctx->name)) {
      return 0;
    }
    if (outlen != NULL) {
      *outlen = ciphertext_len;
    }
    if (secretlen != NULL) {
      *secretlen = shared_secret_len;
    }
    return 1;
  }
  if (secret == NULL || outlen == NULL || secretlen == NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           ctx->name);
    return 0;
  }

  awslc_prov_call_begin(&call, ctx->provctx);
  const int ok = awslc_prov_be_mlkem_encapsulate(ctx->pkey, out, outlen, secret,
                                                 secretlen);
  if (!AWSLC_PROV_CALL_END_CHECK_APPROVED(
          &call, ok, ctx->name, AWSLC_PROV_ENCAPSULATE_OPERATION_DESCRIPTION,
          &ctx->fips_approved)) {
    if (ok) {
      awslc_prov_cleanse(secret, *secretlen);
    }
    return 0;
  }
  return 1;
}

// A NULL |out| asks for the size. A NULL |outlen| beside a buffer is
// tolerated, as OpenSSL's default provider does.
static int awslc_prov_mlkem_kem_decapsulate(void *vctx, unsigned char *out,
                                            size_t *outlen,
                                            const unsigned char *in,
                                            size_t inlen) {
  AWSLC_PROV_MLKEM_KEM_CTX *ctx = (AWSLC_PROV_MLKEM_KEM_CTX *)vctx;
  size_t shared_secret_len = 0;
  AWSLC_PROV_CALL call;

  if (!awslc_prov_mlkem_kem_ready(ctx, AWSLC_PROV_MLKEM_KEM_DECAPSULATE)) {
    return 0;
  }
  if (out == NULL && outlen == NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx->provctx, AWSLC_PROV_R_INVALID_PARAMETER,
                           ctx->name);
    return 0;
  }
  if (out == NULL || outlen == NULL) {
    awslc_prov_call_begin(&call, ctx->provctx);
    const int ok = awslc_prov_be_mlkem_decapsulate(ctx->pkey, NULL,
                                                   &shared_secret_len, NULL, 0);
    if (!AWSLC_PROV_CALL_END(&call, ok, ctx->name)) {
      return 0;
    }
    if (out == NULL) {
      *outlen = shared_secret_len;
      return 1;
    }
    outlen = &shared_secret_len;
  }

  awslc_prov_call_begin(&call, ctx->provctx);
  const int ok =
      awslc_prov_be_mlkem_decapsulate(ctx->pkey, out, outlen, in, inlen);
  if (!AWSLC_PROV_CALL_END_CHECK_APPROVED(
          &call, ok, ctx->name, AWSLC_PROV_DECAPSULATE_OPERATION_DESCRIPTION,
          &ctx->fips_approved)) {
    if (ok) {
      awslc_prov_cleanse(out, *outlen);
    }
    return 0;
  }
  return 1;
}

static const OSSL_PARAM *awslc_prov_mlkem_kem_settable_ctx_params(
    void *vctx, void *provctx) {
  (void)vctx;
  (void)provctx;
  return awslc_prov_mlkem_kem_settable;
}

static int awslc_prov_mlkem_kem_get_ctx_params(void *vctx,
                                               OSSL_PARAM params[]) {
  const AWSLC_PROV_MLKEM_KEM_CTX *ctx = (const AWSLC_PROV_MLKEM_KEM_CTX *)vctx;

  if (ctx == NULL) {
    return 0;
  }
  return awslc_prov_param_set_int(ctx->provctx, params,
                                  OSSL_KEM_PARAM_FIPS_APPROVED_INDICATOR,
                                  ctx->fips_approved);
}

static const OSSL_PARAM *awslc_prov_mlkem_kem_gettable_ctx_params(
    void *vctx, void *provctx) {
  (void)vctx;
  (void)provctx;
  return awslc_prov_mlkem_kem_gettable;
}

const OSSL_DISPATCH awslc_prov_mlkem_kem_functions[] = {
    {OSSL_FUNC_KEM_NEWCTX, (void (*)(void))awslc_prov_mlkem_kem_newctx},
    {OSSL_FUNC_KEM_FREECTX, (void (*)(void))awslc_prov_mlkem_kem_freectx},
    {OSSL_FUNC_KEM_ENCAPSULATE_INIT,
     (void (*)(void))awslc_prov_mlkem_kem_encapsulate_init},
    {OSSL_FUNC_KEM_ENCAPSULATE,
     (void (*)(void))awslc_prov_mlkem_kem_encapsulate},
    {OSSL_FUNC_KEM_DECAPSULATE_INIT,
     (void (*)(void))awslc_prov_mlkem_kem_decapsulate_init},
    {OSSL_FUNC_KEM_DECAPSULATE,
     (void (*)(void))awslc_prov_mlkem_kem_decapsulate},
    {OSSL_FUNC_KEM_SET_CTX_PARAMS,
     (void (*)(void))awslc_prov_mlkem_kem_set_ctx_params},
    {OSSL_FUNC_KEM_SETTABLE_CTX_PARAMS,
     (void (*)(void))awslc_prov_mlkem_kem_settable_ctx_params},
    {OSSL_FUNC_KEM_GET_CTX_PARAMS,
     (void (*)(void))awslc_prov_mlkem_kem_get_ctx_params},
    {OSSL_FUNC_KEM_GETTABLE_CTX_PARAMS,
     (void (*)(void))awslc_prov_mlkem_kem_gettable_ctx_params},
    OSSL_DISPATCH_END};
