// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/aes.h>
#include <openssl/kdf.h>
#include <openssl/mem.h>

#include "../../internal.h"
#include "../service_indicator/internal.h"

// The low 16 bits of the counter block start at zero, so a single derivation
// can produce at most 2^16 blocks. This is the 2^23-bit limit in RFC 3711,
// Section 4.3.3.
#define SRTPKDF_MAX_OUTPUT_LEN (AES_BLOCK_SIZE << 16)

int SRTPKDF(uint8_t *out, size_t out_len, const uint8_t *key, size_t key_len,
            const uint8_t *salt, size_t salt_len, uint8_t label,
            uint64_t index, uint32_t kdr) {
  SET_DIT_AUTO_RESET;

  if (out == NULL || out_len == 0 || out_len > SRTPKDF_MAX_OUTPUT_LEN ||
      key == NULL || (key_len != 16 && key_len != 24 && key_len != 32) ||
      salt == NULL || salt_len != SRTPKDF_SALT_LEN ||
      label > SRTPKDF_LABEL_SRTCP_SALT || (index >> 48) != 0 ||
      kdr > (1u << 24) || (kdr & (kdr - 1)) != 0) {
    return 0;
  }

  AES_KEY aes_key;
  if (AES_set_encrypt_key(key, (unsigned)key_len * 8, &aes_key) != 0) {
    return 0;
  }

  // iv = ((label || (index DIV kdr)) XOR salt) || 0x0000, where "DIV 0" is
  // defined to be zero and the operands of the XOR are right-aligned.
  uint8_t iv[AES_BLOCK_SIZE] = {0};
  const uint64_t r = kdr == 0 ? 0 : index / kdr;
  CRYPTO_store_u64_be(&iv[SRTPKDF_SALT_LEN - 8], ((uint64_t)label << 48) | r);
  for (size_t i = 0; i < SRTPKDF_SALT_LEN; i++) {
    iv[i] ^= salt[i];
  }

  // |AES_ctr128_encrypt| updates the indicator state itself, so lock the state
  // to count the derivation as one service.
  FIPS_service_indicator_lock_state();
  uint8_t ecount_buf[AES_BLOCK_SIZE];
  unsigned int num = 0;
  OPENSSL_memset(out, 0, out_len);
  AES_ctr128_encrypt(out, out, out_len, &aes_key, iv, ecount_buf, &num);
  FIPS_service_indicator_unlock_state();

  OPENSSL_cleanse(&aes_key, sizeof(aes_key));
  OPENSSL_cleanse(iv, sizeof(iv));
  OPENSSL_cleanse(ecount_buf, sizeof(ecount_buf));

  FIPS_service_indicator_update_state();
  return 1;
}
