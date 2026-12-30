// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_FRONTEND_UTILS_H
#define AWSLC_PROVIDER_FRONTEND_UTILS_H

#include <stddef.h>

#include <openssl/core.h>

#include "boundary/utils.h"
#include "frontend/provider.h"

#if defined(__cplusplus)
extern "C" {
#endif

// Answer |key| in |params| with |value|. Succeeds when |key| is not requested;
// a failed set raises AWSLC_PROV_R_INVALID_PARAMETER naming |key|, except that
// a NULL |ctx| raises nothing.
int awslc_prov_param_set_int(const AWSLC_PROV_CTX *ctx, OSSL_PARAM params[],
                             const char *key, int value);
int awslc_prov_param_set_uint(const AWSLC_PROV_CTX *ctx, OSSL_PARAM params[],
                              const char *key, unsigned int value);
int awslc_prov_param_set_size_t(const AWSLC_PROV_CTX *ctx, OSSL_PARAM params[],
                                const char *key, size_t value);
int awslc_prov_param_set_utf8_string(const AWSLC_PROV_CTX *ctx,
                                     OSSL_PARAM params[], const char *key,
                                     const char *value);
int awslc_prov_param_set_utf8_ptr(const AWSLC_PROV_CTX *ctx,
                                  OSSL_PARAM params[], const char *key,
                                  const char *value);
int awslc_prov_param_set_octet_string(const AWSLC_PROV_CTX *ctx,
                                      OSSL_PARAM params[], const char *key,
                                      const void *value, size_t len);

// Copy the UTF-8 string in |p| into |buf| and NUL-terminate it, reading no
// further than |p->data_size|. Fails, for the caller to raise, when |p| holds
// another type or the string and its NUL do not fit in |size| bytes.
int awslc_prov_param_get_utf8_string(const OSSL_PARAM *p, char *buf,
                                     size_t size);

// Read the digest name in |p| into |*out| as its canonical name, from
// awslc_prov_digest_canonical_name. A NULL |p| succeeds and leaves |*out|; an
// unreadable or unknown name raises AWSLC_PROV_R_INVALID_PARAMETER naming it.
int awslc_prov_param_get_digest(const AWSLC_PROV_CTX *ctx, const OSSL_PARAM *p,
                                const char **out);

// Read the integer param |key| from |params| into |out|. An absent key
// succeeds with |out->data| NULL.
int awslc_prov_param_get_bn(const AWSLC_PROV_CTX *provctx,
                            const OSSL_PARAM params[], const char *key,
                            AWSLC_PROV_BN_BYTES *out);

// Answer a request for |key| in |params| with |bn| under OSSL_PARAM_set_BN's
// contract, including a NULL |data| size probe. Succeeds when |key| is not
// requested; fails when it is and |bn| is NULL. A buffer short of the value
// raises AWSLC_PROV_R_OUTPUT_BUFFER_TOO_SMALL and reports the size to retry
// with.
int awslc_prov_param_set_bn(const AWSLC_PROV_CTX *provctx,
                            OSSL_PARAM params[], const char *key,
                            const void *bn);

typedef struct {
  const char *key;
  const void *bn;
} AWSLC_PROV_PARAM_BN;

// Encode |bn| as |*param| over a new buffer of exactly its length, for an
// export callback. The caller passes the param on, then wipes the buffer with
// awslc_prov_clear_free(*buffer, *size).
int awslc_prov_param_encode_bn(const AWSLC_PROV_CTX *ctx,
                               const AWSLC_PROV_PARAM_BN *bn, OSSL_PARAM *param,
                               unsigned char **buffer, size_t *size);

#if defined(__cplusplus)
}  // extern "C"
#endif

#endif  // AWSLC_PROVIDER_FRONTEND_UTILS_H
