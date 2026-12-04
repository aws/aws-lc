// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/ec.h>

#include <openssl/digest.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/mem.h>

#include "../fipsmodule/cpucap/internal.h"
#include "../fipsmodule/service_indicator/internal.h"
#include "../internal.h"


int ECDH_KDF_X9_62(uint8_t *out, size_t out_len, const uint8_t *secret,
                   size_t secret_len, const uint8_t *info, size_t info_len,
                   const EVP_MD *digest) {
  SET_DIT_AUTO_RESET;

  // This limit also ensures that the 32-bit block counter cannot wrap.
  const size_t max_len = (size_t)1 << 30;
  if (out == NULL || out_len == 0 || out_len > max_len || secret == NULL ||
      secret_len == 0 || secret_len > max_len ||
      (info == NULL && info_len != 0) || info_len > max_len) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_PARAMETERS);
    return 0;
  }
  if (digest != EVP_sha1() && digest != EVP_sha224() &&
      digest != EVP_sha256() && digest != EVP_sha384() &&
      digest != EVP_sha512()) {
    OPENSSL_PUT_ERROR(EVP, EVP_R_INVALID_DIGEST_TYPE);
    return 0;
  }

  // X9.63 is outside the FIPS module. Do not report its component hashes as
  // approved services on behalf of the caller.
  FIPS_service_indicator_lock_state();
  EVP_MD_CTX ctx;
  EVP_MD_CTX_init(&ctx);
  uint8_t block[EVP_MAX_MD_SIZE];
  size_t done = 0;
  int ret = 0;

  // SEC 1 v2, section 3.6.1: Hash(Z || Counter || SharedInfo).
  for (uint32_t i = 1; done < out_len; i++) {
    uint8_t counter[4];
    CRYPTO_store_u32_be(counter, i);
    unsigned int block_len = 0;
    if (!EVP_DigestInit_ex(&ctx, digest, NULL) ||
        !EVP_DigestUpdate(&ctx, secret, secret_len) ||
        !EVP_DigestUpdate(&ctx, counter, sizeof(counter)) ||
        (info_len != 0 && !EVP_DigestUpdate(&ctx, info, info_len)) ||
        !EVP_DigestFinal_ex(&ctx, block, &block_len)) {
      goto end;
    }
    size_t n = out_len - done;
    if (n > block_len) {
      n = block_len;
    }
    OPENSSL_memcpy(out + done, block, n);
    done += n;
  }
  ret = 1;

end:
  if (!ret) {
    OPENSSL_cleanse(out, done);
  }
  OPENSSL_cleanse(block, sizeof(block));
  EVP_MD_CTX_cleanse(&ctx);
  FIPS_service_indicator_unlock_state();
  return ret;
}
