// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_TEST_FRONTEND_OPERATIONS_CIPHERS_CIPHERS_TEST_H
#define AWSLC_PROVIDER_TEST_FRONTEND_OPERATIONS_CIPHERS_CIPHERS_TEST_H

#include "test/test_fixture.h"

#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/params.h>

#include <stdint.h>

#include <algorithm>
#include <vector>

namespace awslc_provider_test {

// Streams |in| through an initialized |ctx| in pieces of |chunks| bytes, then
// the rest, then final.
inline bool Stream(EVP_CIPHER_CTX *ctx, const Bytes &in,
                   const std::vector<size_t> &chunks, Bytes *out) {
  const int block = EVP_CIPHER_CTX_get_block_size(ctx);
  out->assign(in.size() + block, 0);
  size_t done = 0;
  size_t written = 0;
  std::vector<size_t> pieces = chunks;
  pieces.push_back(SIZE_MAX);
  for (size_t piece : pieces) {
    const size_t len = std::min(piece, in.size() - done);
    int n = 0;
    if (!EVP_CipherUpdate(ctx, out->data() + written, &n, in.data() + done,
                          static_cast<int>(len))) {
      return false;
    }
    done += len;
    written += n;
  }
  int n = 0;
  if (!EVP_CipherFinal_ex(ctx, out->data() + written, &n)) {
    return false;
  }
  out->resize(written + n);
  return true;
}

// One whole encryption or decryption of |in| through |cipher|.
inline bool Crypt(EVP_CIPHER *cipher, int encrypt, const Bytes &key,
                  const Bytes &iv, const Bytes &in, unsigned int padding,
                  Bytes *out, const std::vector<size_t> &chunks = {}) {
  CipherCtxPtr ctx(EVP_CIPHER_CTX_new());
  OSSL_PARAM params[] = {
      OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_PADDING, &padding),
      OSSL_PARAM_construct_end()};
  return ctx &&
         EVP_CipherInit_ex2(ctx.get(), cipher, DataOrNull(key), DataOrNull(iv),
                            encrypt, params) &&
         Stream(ctx.get(), in, chunks, out);
}

}  // namespace awslc_provider_test

#endif  // AWSLC_PROVIDER_TEST_FRONTEND_OPERATIONS_CIPHERS_CIPHERS_TEST_H
