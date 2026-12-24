// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_FRONTEND_OPERATIONS_CIPHERS_CIPHERS_H
#define AWSLC_PROVIDER_FRONTEND_OPERATIONS_CIPHERS_CIPHERS_H

// The frontend contract for the cipher operation: one generic implementation
// over boundary/ciphers.h, driven by a per-algorithm AWSLC_PROV_CIPHER row.

#include <openssl/core_dispatch.h>

#if defined(__cplusplus)
extern "C" {
#endif

// One cipher algorithm. Key, IV, and block lengths are AWS-LC's, read from
// the EVP_CIPHER.
typedef struct {
  // OpenSSL's canonical name, the first in its AWSLC_PROV_NAMES_* string.
  const char *name;
  // The family's AWSLC_PROV_DECLARE_CIPHER_BACKEND getter.
  const void *(*evp_cipher)(void);
  // OpenSSL's EVP_CIPH_*_MODE, which AWS-LC numbers differently past CTR.
  unsigned int mode;
} AWSLC_PROV_CIPHER;

void *awslc_prov_cipher_newctx(void *provctx, const AWSLC_PROV_CIPHER *cipher);
int awslc_prov_cipher_get_params(OSSL_PARAM params[],
                                 const AWSLC_PROV_CIPHER *cipher);

OSSL_FUNC_cipher_freectx_fn awslc_prov_cipher_freectx;
OSSL_FUNC_cipher_dupctx_fn awslc_prov_cipher_dupctx;
OSSL_FUNC_cipher_encrypt_init_fn awslc_prov_cipher_encrypt_init;
OSSL_FUNC_cipher_decrypt_init_fn awslc_prov_cipher_decrypt_init;
OSSL_FUNC_cipher_update_fn awslc_prov_cipher_update_op;
OSSL_FUNC_cipher_final_fn awslc_prov_cipher_final_op;
OSSL_FUNC_cipher_cipher_fn awslc_prov_cipher_cipher_op;
OSSL_FUNC_cipher_gettable_params_fn awslc_prov_cipher_gettable_params;
OSSL_FUNC_cipher_get_ctx_params_fn awslc_prov_cipher_get_ctx_params;
OSSL_FUNC_cipher_gettable_ctx_params_fn awslc_prov_cipher_gettable_ctx_params;
OSSL_FUNC_cipher_set_ctx_params_fn awslc_prov_cipher_set_ctx_params;
OSSL_FUNC_cipher_settable_ctx_params_fn awslc_prov_cipher_settable_ctx_params;

// Declare one row's context-free slots at the exact types OpenSSL calls.
#define AWSLC_PROV_DECLARE_CIPHER_SLOTS(algorithm)                   \
  static OSSL_FUNC_cipher_newctx_fn awslc_prov_##algorithm##_newctx; \
  static OSSL_FUNC_cipher_get_params_fn awslc_prov_##algorithm##_get_params

// Emit the table only after the row's slot bodies above it are defined.
#define AWSLC_PROV_CIPHER_DISPATCH_TABLE(algorithm)                           \
  const OSSL_DISPATCH awslc_prov_##algorithm##_functions[] = {                \
      {OSSL_FUNC_CIPHER_NEWCTX,                                               \
       (void (*)(void))awslc_prov_##algorithm##_newctx},                      \
      {OSSL_FUNC_CIPHER_FREECTX, (void (*)(void))awslc_prov_cipher_freectx},  \
      {OSSL_FUNC_CIPHER_DUPCTX, (void (*)(void))awslc_prov_cipher_dupctx},    \
      {OSSL_FUNC_CIPHER_ENCRYPT_INIT,                                         \
       (void (*)(void))awslc_prov_cipher_encrypt_init},                       \
      {OSSL_FUNC_CIPHER_DECRYPT_INIT,                                         \
       (void (*)(void))awslc_prov_cipher_decrypt_init},                       \
      {OSSL_FUNC_CIPHER_UPDATE, (void (*)(void))awslc_prov_cipher_update_op}, \
      {OSSL_FUNC_CIPHER_FINAL, (void (*)(void))awslc_prov_cipher_final_op},   \
      {OSSL_FUNC_CIPHER_CIPHER, (void (*)(void))awslc_prov_cipher_cipher_op}, \
      {OSSL_FUNC_CIPHER_GET_PARAMS,                                           \
       (void (*)(void))awslc_prov_##algorithm##_get_params},                  \
      {OSSL_FUNC_CIPHER_GETTABLE_PARAMS,                                      \
       (void (*)(void))awslc_prov_cipher_gettable_params},                    \
      {OSSL_FUNC_CIPHER_GET_CTX_PARAMS,                                       \
       (void (*)(void))awslc_prov_cipher_get_ctx_params},                     \
      {OSSL_FUNC_CIPHER_GETTABLE_CTX_PARAMS,                                  \
       (void (*)(void))awslc_prov_cipher_gettable_ctx_params},                \
      {OSSL_FUNC_CIPHER_SET_CTX_PARAMS,                                       \
       (void (*)(void))awslc_prov_cipher_set_ctx_params},                     \
      {OSSL_FUNC_CIPHER_SETTABLE_CTX_PARAMS,                                  \
       (void (*)(void))awslc_prov_cipher_settable_ctx_params},                \
      OSSL_DISPATCH_END}

#define AWSLC_PROV_DECLARE_CIPHER_TABLE(algorithm) \
  extern const OSSL_DISPATCH awslc_prov_##algorithm##_functions[]

// frontend/operations/ciphers/aes.c
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_128_ecb);
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_192_ecb);
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_256_ecb);
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_128_cbc);
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_192_cbc);
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_256_cbc);
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_128_ctr);
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_192_ctr);
AWSLC_PROV_DECLARE_CIPHER_TABLE(aes_256_ctr);

#if defined(__cplusplus)
}  // extern "C"
#endif

#endif  // AWSLC_PROVIDER_FRONTEND_OPERATIONS_CIPHERS_CIPHERS_H
