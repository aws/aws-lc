// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/params.h>

#include "boundary.h"
#include "boundary/utils.h"
#include "frontend/provider.h"
#include "frontend/utils.h"

static int awslc_prov_param_settled(const AWSLC_PROV_CTX *ctx, int ok,
                                    const char *key) {
  if (!ok) {
    AWSLC_PROV_ERROR_RAISE(ctx, AWSLC_PROV_R_INVALID_PARAMETER, key);
  }
  return ok;
}

// As awslc_prov_param_settled, for a string set of |type|. OpenSSL refuses a
// value that does not fit only after checking the type and recording the size
// to retry with, so that combination is a short buffer.
static int awslc_prov_param_string_settled(const AWSLC_PROV_CTX *ctx,
                                           const OSSL_PARAM *p,
                                           unsigned int type, int ok,
                                           const char *key) {
  if (!ok) {
    const int too_small = p->data_type == type && p->data != NULL &&
                          p->data_size < p->return_size;
    AWSLC_PROV_ERROR_RAISE(ctx,
                           too_small ? AWSLC_PROV_R_OUTPUT_BUFFER_TOO_SMALL
                                     : AWSLC_PROV_R_INVALID_PARAMETER,
                           key);
  }
  return ok;
}

int awslc_prov_param_set_int(const AWSLC_PROV_CTX *ctx, OSSL_PARAM params[],
                             const char *key, int value) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, key);

  return p == NULL ||
         awslc_prov_param_settled(ctx, OSSL_PARAM_set_int(p, value), key);
}

int awslc_prov_param_set_uint(const AWSLC_PROV_CTX *ctx, OSSL_PARAM params[],
                              const char *key, unsigned int value) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, key);

  return p == NULL ||
         awslc_prov_param_settled(ctx, OSSL_PARAM_set_uint(p, value), key);
}

int awslc_prov_param_set_size_t(const AWSLC_PROV_CTX *ctx, OSSL_PARAM params[],
                                const char *key, size_t value) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, key);

  return p == NULL ||
         awslc_prov_param_settled(ctx, OSSL_PARAM_set_size_t(p, value), key);
}

int awslc_prov_param_set_utf8_string(const AWSLC_PROV_CTX *ctx,
                                     OSSL_PARAM params[], const char *key,
                                     const char *value) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, key);

  return p == NULL || awslc_prov_param_string_settled(
                          ctx, p, OSSL_PARAM_UTF8_STRING,
                          OSSL_PARAM_set_utf8_string(p, value), key);
}

int awslc_prov_param_set_utf8_ptr(const AWSLC_PROV_CTX *ctx,
                                  OSSL_PARAM params[], const char *key,
                                  const char *value) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, key);

  return p == NULL ||
         awslc_prov_param_settled(ctx, OSSL_PARAM_set_utf8_ptr(p, value), key);
}

int awslc_prov_param_set_octet_string(const AWSLC_PROV_CTX *ctx,
                                      OSSL_PARAM params[], const char *key,
                                      const void *value, size_t len) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, key);

  return p == NULL || awslc_prov_param_string_settled(
                          ctx, p, OSSL_PARAM_OCTET_STRING,
                          OSSL_PARAM_set_octet_string(p, value, len), key);
}

int awslc_prov_param_get_utf8_string(const OSSL_PARAM *p, char *buf,
                                     size_t size) {
  // A NULL destination would have OpenSSL allocate one.
  return buf != NULL && OSSL_PARAM_get_utf8_string(p, &buf, size);
}

int awslc_prov_param_get_digest(const AWSLC_PROV_CTX *ctx, const OSSL_PARAM *p,
                                const char **out) {
  char name[64];
  const char *canonical = NULL;

  if (p == NULL) {
    return 1;
  }
  if (!awslc_prov_param_get_utf8_string(p, name, sizeof(name)) ||
      (canonical = awslc_prov_digest_canonical_name(name)) == NULL) {
    AWSLC_PROV_ERROR_RAISE(ctx, AWSLC_PROV_R_INVALID_PARAMETER, p->key);
    return 0;
  }
  *out = canonical;
  return 1;
}

static int awslc_prov_param_is_integer(const OSSL_PARAM *p) {
  return p->data_type == OSSL_PARAM_UNSIGNED_INTEGER ||
         p->data_type == OSSL_PARAM_INTEGER;
}

int awslc_prov_param_get_octets(const AWSLC_PROV_CTX *provctx,
                                const OSSL_PARAM params[], const char *key,
                                const unsigned char **data, size_t *len) {
  const OSSL_PARAM *p = OSSL_PARAM_locate_const(params, key);
  const void *value = NULL;

  *data = NULL;
  *len = 0;
  if (p == NULL) {
    return 1;
  }
  if (!OSSL_PARAM_get_octet_string_ptr(p, &value, len)) {
    AWSLC_PROV_ERROR_RAISE(provctx, AWSLC_PROV_R_INVALID_PARAMETER, key);
    return 0;
  }
  if (*len > 0) {
    *data = (const unsigned char *)value;
  }
  return 1;
}

int awslc_prov_param_get_bn(const AWSLC_PROV_CTX *provctx,
                            const OSSL_PARAM params[], const char *key,
                            AWSLC_PROV_BN_BYTES *out) {
  const OSSL_PARAM *p = OSSL_PARAM_locate_const(params, key);

  out->data = NULL;
  out->len = 0;
  out->is_signed = 0;
  if (p == NULL) {
    return 1;
  }
  if (!awslc_prov_param_is_integer(p) || p->data == NULL) {
    AWSLC_PROV_ERROR_RAISE(provctx, AWSLC_PROV_R_INVALID_PARAMETER, key);
    return 0;
  }
  out->data = (const unsigned char *)p->data;
  out->len = p->data_size;
  out->is_signed = p->data_type == OSSL_PARAM_INTEGER;
  return 1;
}

int awslc_prov_param_set_bn(const AWSLC_PROV_CTX *provctx,
                            OSSL_PARAM params[], const char *key,
                            const void *bn) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, key);
  size_t written = 0;
  AWSLC_PROV_CALL call;

  if (p == NULL) {
    return 1;
  }
  p->return_size = 0;
  if (!awslc_prov_param_is_integer(p) || bn == NULL) {
    AWSLC_PROV_ERROR_RAISE(provctx, AWSLC_PROV_R_INVALID_PARAMETER, key);
    return 0;
  }
  int is_signed = p->data_type == OSSL_PARAM_INTEGER;

  awslc_prov_call_begin(&call, provctx);
  if (!awslc_prov_bn_to_bytes(bn, is_signed, NULL, 0, &written)) {
    return AWSLC_PROV_CALL_END(&call, 0, key);
  }
  // A short buffer reports the size the caller retries with.
  p->return_size = written;
  if (p->data != NULL && p->data_size < written) {
    (void)AWSLC_PROV_CALL_END(&call, 1, key);
    AWSLC_PROV_ERROR_RAISE(provctx, AWSLC_PROV_R_OUTPUT_BUFFER_TOO_SMALL, key);
    return 0;
  }
  int ok = awslc_prov_bn_to_bytes(bn, is_signed, (unsigned char *)p->data,
                                  p->data_size, &written);
  p->return_size = written;
  return AWSLC_PROV_CALL_END(&call, ok, key);
}

int awslc_prov_param_encode_bn(const AWSLC_PROV_CTX *ctx,
                               const AWSLC_PROV_PARAM_BN *bn, OSSL_PARAM *param,
                               unsigned char **buffer, size_t *size) {
  unsigned char *out = NULL;
  size_t len = 0;
  size_t written = 0;
  AWSLC_PROV_CALL call;

  *buffer = NULL;
  *size = 0;
  awslc_prov_call_begin(&call, ctx);
  int ok = awslc_prov_bn_to_bytes(bn->bn, 0, NULL, 0, &len);
  if (ok) {
    out = awslc_prov_zalloc(len);
    ok = out != NULL;
  }
  ok = ok && awslc_prov_bn_to_bytes(bn->bn, 0, out, len, &written);
  if (!AWSLC_PROV_CALL_END(&call, ok, bn->key)) {
    awslc_prov_clear_free(out, len);
    return 0;
  }
  *param = OSSL_PARAM_construct_BN(bn->key, out, len);
  *buffer = out;
  *size = len;
  return 1;
}

int awslc_prov_param_set_octets(const AWSLC_PROV_CTX *ctx, OSSL_PARAM params[],
                                const AWSLC_PROV_PARAM_OCTETS *octets) {
  OSSL_PARAM *p = OSSL_PARAM_locate(params, octets->key);
  size_t len = 0;
  AWSLC_PROV_CALL call;

  if (p == NULL) {
    return 1;
  }
  p->return_size = 0;
  if (p->data_type != OSSL_PARAM_OCTET_STRING) {
    AWSLC_PROV_ERROR_RAISE(ctx, AWSLC_PROV_R_INVALID_PARAMETER, octets->key);
    return 0;
  }

  awslc_prov_call_begin(&call, ctx);
  if (!octets->write(octets->source, NULL, 0, &len)) {
    return AWSLC_PROV_CALL_END(&call, 0, octets->key);
  }
  // A short buffer reports the size the caller retries with.
  p->return_size = len;
  if (p->data == NULL) {
    return AWSLC_PROV_CALL_END(&call, 1, octets->key);
  }
  if (p->data_size < len) {
    (void)AWSLC_PROV_CALL_END(&call, 1, octets->key);
    AWSLC_PROV_ERROR_RAISE(ctx, AWSLC_PROV_R_OUTPUT_BUFFER_TOO_SMALL,
                           octets->key);
    return 0;
  }
  int ok = octets->write(octets->source, (unsigned char *)p->data, p->data_size,
                         &len);
  p->return_size = len;
  return AWSLC_PROV_CALL_END(&call, ok, octets->key);
}

int awslc_prov_param_encode_octets(const AWSLC_PROV_CTX *ctx,
                                   const AWSLC_PROV_PARAM_OCTETS *octets,
                                   OSSL_PARAM *param, unsigned char **buffer,
                                   size_t *size) {
  unsigned char *out = NULL;
  size_t len = 0;
  size_t written = 0;
  AWSLC_PROV_CALL call;

  *buffer = NULL;
  *size = 0;
  awslc_prov_call_begin(&call, ctx);
  int ok = octets->write(octets->source, NULL, 0, &len);
  if (ok) {
    out = awslc_prov_zalloc(len);
    ok = out != NULL;
  }
  // The value must not change between the probe and the write.
  ok = ok && octets->write(octets->source, out, len, &written) &&
       written == len;
  if (!AWSLC_PROV_CALL_END(&call, ok, octets->key)) {
    awslc_prov_clear_free(out, len);
    return 0;
  }
  *param = OSSL_PARAM_construct_octet_string(octets->key, out, len);
  *buffer = out;
  *size = len;
  return 1;
}
