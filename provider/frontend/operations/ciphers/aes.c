// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// Front side: the AES cipher rows, each over the generic cipher slots.

#include <openssl/evp.h>

#include "boundary/operations/aes.h"
#include "frontend/operations/ciphers/ciphers.h"

// AES-128-ECB

static const AWSLC_PROV_CIPHER awslc_prov_aes_128_ecb = {
    .name = "AES-128-ECB",
    .evp_cipher = awslc_prov_be_aes_128_ecb_evp_cipher,
    .mode = EVP_CIPH_ECB_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_128_ecb);

static void *awslc_prov_aes_128_ecb_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_128_ecb);
}

static int awslc_prov_aes_128_ecb_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_128_ecb);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_128_ecb);

// AES-192-ECB

static const AWSLC_PROV_CIPHER awslc_prov_aes_192_ecb = {
    .name = "AES-192-ECB",
    .evp_cipher = awslc_prov_be_aes_192_ecb_evp_cipher,
    .mode = EVP_CIPH_ECB_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_192_ecb);

static void *awslc_prov_aes_192_ecb_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_192_ecb);
}

static int awslc_prov_aes_192_ecb_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_192_ecb);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_192_ecb);

// AES-256-ECB

static const AWSLC_PROV_CIPHER awslc_prov_aes_256_ecb = {
    .name = "AES-256-ECB",
    .evp_cipher = awslc_prov_be_aes_256_ecb_evp_cipher,
    .mode = EVP_CIPH_ECB_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_256_ecb);

static void *awslc_prov_aes_256_ecb_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_256_ecb);
}

static int awslc_prov_aes_256_ecb_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_256_ecb);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_256_ecb);

// AES-128-CBC

static const AWSLC_PROV_CIPHER awslc_prov_aes_128_cbc = {
    .name = "AES-128-CBC",
    .evp_cipher = awslc_prov_be_aes_128_cbc_evp_cipher,
    .mode = EVP_CIPH_CBC_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_128_cbc);

static void *awslc_prov_aes_128_cbc_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_128_cbc);
}

static int awslc_prov_aes_128_cbc_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_128_cbc);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_128_cbc);

// AES-192-CBC

static const AWSLC_PROV_CIPHER awslc_prov_aes_192_cbc = {
    .name = "AES-192-CBC",
    .evp_cipher = awslc_prov_be_aes_192_cbc_evp_cipher,
    .mode = EVP_CIPH_CBC_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_192_cbc);

static void *awslc_prov_aes_192_cbc_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_192_cbc);
}

static int awslc_prov_aes_192_cbc_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_192_cbc);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_192_cbc);

// AES-256-CBC

static const AWSLC_PROV_CIPHER awslc_prov_aes_256_cbc = {
    .name = "AES-256-CBC",
    .evp_cipher = awslc_prov_be_aes_256_cbc_evp_cipher,
    .mode = EVP_CIPH_CBC_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_256_cbc);

static void *awslc_prov_aes_256_cbc_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_256_cbc);
}

static int awslc_prov_aes_256_cbc_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_256_cbc);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_256_cbc);

// AES-128-CTR

static const AWSLC_PROV_CIPHER awslc_prov_aes_128_ctr = {
    .name = "AES-128-CTR",
    .evp_cipher = awslc_prov_be_aes_128_ctr_evp_cipher,
    .mode = EVP_CIPH_CTR_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_128_ctr);

static void *awslc_prov_aes_128_ctr_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_128_ctr);
}

static int awslc_prov_aes_128_ctr_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_128_ctr);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_128_ctr);

// AES-192-CTR

static const AWSLC_PROV_CIPHER awslc_prov_aes_192_ctr = {
    .name = "AES-192-CTR",
    .evp_cipher = awslc_prov_be_aes_192_ctr_evp_cipher,
    .mode = EVP_CIPH_CTR_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_192_ctr);

static void *awslc_prov_aes_192_ctr_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_192_ctr);
}

static int awslc_prov_aes_192_ctr_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_192_ctr);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_192_ctr);

// AES-256-CTR

static const AWSLC_PROV_CIPHER awslc_prov_aes_256_ctr = {
    .name = "AES-256-CTR",
    .evp_cipher = awslc_prov_be_aes_256_ctr_evp_cipher,
    .mode = EVP_CIPH_CTR_MODE,
};

AWSLC_PROV_DECLARE_CIPHER_SLOTS(aes_256_ctr);

static void *awslc_prov_aes_256_ctr_newctx(void *provctx) {
  return awslc_prov_cipher_newctx(provctx, &awslc_prov_aes_256_ctr);
}

static int awslc_prov_aes_256_ctr_get_params(OSSL_PARAM params[]) {
  return awslc_prov_cipher_get_params(params, &awslc_prov_aes_256_ctr);
}

AWSLC_PROV_CIPHER_DISPATCH_TABLE(aes_256_ctr);
