// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_BOUNDARY_OPERATIONS_AES_H
#define AWSLC_PROVIDER_BOUNDARY_OPERATIONS_AES_H

#include "boundary/ciphers.h"

#if defined(__cplusplus)
extern "C" {
#endif

// AES, from backend/operations/ciphers/aes.c.
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_128_ecb);
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_192_ecb);
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_256_ecb);
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_128_cbc);
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_192_cbc);
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_256_cbc);
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_128_ctr);
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_192_ctr);
AWSLC_PROV_DECLARE_CIPHER_BACKEND(aes_256_ctr);

#if defined(__cplusplus)
}  // extern "C"
#endif

#endif  // AWSLC_PROVIDER_BOUNDARY_OPERATIONS_AES_H
