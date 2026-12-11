// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_FRONTEND_OPERATIONS_MLKEM_H
#define AWSLC_PROVIDER_FRONTEND_OPERATIONS_MLKEM_H

#include <openssl/core.h>

#include "boundary/operations/mlkem.h"
#include "frontend/provider.h"

#if defined(__cplusplus)
extern "C" {
#endif

// The keydata of the ML-KEM key managers. A KEM reads it at init and takes its
// own reference to |pkey|.
typedef struct {
  AWSLC_PROV_CTX *provctx;
  AWSLC_PROV_MLKEM_VARIANT variant;
  // An AWS-LC EVP_PKEY, NULL until an import, generation, or set_params fills
  // it. Never mutated or replaced once set.
  void *pkey;
  int has_private;
} AWSLC_PROV_MLKEM_KEY;

// |variant|'s canonical fetch name.
const char *awslc_prov_mlkem_name(AWSLC_PROV_MLKEM_VARIANT variant);

// frontend/operations/keymgmt/mlkem.c
extern const OSSL_DISPATCH awslc_prov_mlkem_512_keymgmt_functions[];
extern const OSSL_DISPATCH awslc_prov_mlkem_768_keymgmt_functions[];
extern const OSSL_DISPATCH awslc_prov_mlkem_1024_keymgmt_functions[];

// frontend/operations/kem/mlkem.c
extern const OSSL_DISPATCH awslc_prov_mlkem_kem_functions[];

#if defined(__cplusplus)
}  // extern "C"
#endif

#endif  // AWSLC_PROVIDER_FRONTEND_OPERATIONS_MLKEM_H
