// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/evp.h>

#include "boundary/operations/mlkem.h"

int awslc_prov_be_mlkem_encapsulate(const void *key, unsigned char *ciphertext,
                                    size_t *ciphertext_len,
                                    unsigned char *shared_secret,
                                    size_t *shared_secret_len) {
  EVP_PKEY_CTX *ctx = NULL;
  int ok = 0;

  if (key == NULL) {
    return 0;
  }
  ctx = EVP_PKEY_CTX_new((EVP_PKEY *)key, NULL);
  ok = ctx != NULL && EVP_PKEY_encapsulate(ctx, ciphertext, ciphertext_len,
                                           shared_secret, shared_secret_len);
  EVP_PKEY_CTX_free(ctx);
  return ok;
}

int awslc_prov_be_mlkem_decapsulate(const void *key,
                                    unsigned char *shared_secret,
                                    size_t *shared_secret_len,
                                    const unsigned char *ciphertext,
                                    size_t ciphertext_len) {
  EVP_PKEY_CTX *ctx = NULL;
  int ok = 0;

  if (key == NULL) {
    return 0;
  }
  ctx = EVP_PKEY_CTX_new((EVP_PKEY *)key, NULL);
  ok =
      ctx != NULL && EVP_PKEY_decapsulate(ctx, shared_secret, shared_secret_len,
                                          ciphertext, ciphertext_len);
  EVP_PKEY_CTX_free(ctx);
  return ok;
}
