// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/cipher.h>

#include "boundary/operations/aes.h"

const void *awslc_prov_be_aes_128_ecb_evp_cipher(void) {
  return EVP_aes_128_ecb();
}

const void *awslc_prov_be_aes_192_ecb_evp_cipher(void) {
  return EVP_aes_192_ecb();
}

const void *awslc_prov_be_aes_256_ecb_evp_cipher(void) {
  return EVP_aes_256_ecb();
}

const void *awslc_prov_be_aes_128_cbc_evp_cipher(void) {
  return EVP_aes_128_cbc();
}

const void *awslc_prov_be_aes_192_cbc_evp_cipher(void) {
  return EVP_aes_192_cbc();
}

const void *awslc_prov_be_aes_256_cbc_evp_cipher(void) {
  return EVP_aes_256_cbc();
}

const void *awslc_prov_be_aes_128_ctr_evp_cipher(void) {
  return EVP_aes_128_ctr();
}

const void *awslc_prov_be_aes_192_ctr_evp_cipher(void) {
  return EVP_aes_192_ctr();
}

const void *awslc_prov_be_aes_256_ctr_evp_cipher(void) {
  return EVP_aes_256_ctr();
}
