// Written by Dr Stephen N Henson (steve@openssl.org) for the OpenSSL project.
// Copyright (c) 2015 The OpenSSL Project.  All rights reserved.
// SPDX-License-Identifier: Apache-2.0

#include <limits.h>
#include <stdlib.h>
#include <string.h>

#include <algorithm>
#include <string>
#include <vector>

#include <gtest/gtest.h>

#include <openssl/aes.h>
#include <openssl/chacha.h>
#include <openssl/cipher.h>
#include <openssl/err.h>
#include <openssl/nid.h>
#include <openssl/obj.h>
#include <openssl/rand.h>
#include <openssl/sha.h>
#include <openssl/span.h>

#include "../fipsmodule/cipher/internal.h"
#include "../internal.h"
#include "../test/file_test.h"
#include "../test/test_util.h"
#include "../test/wycheproof_util.h"
#include "./internal.h"


static const EVP_CIPHER *GetCipher(const std::string &name) {
  if (name == "DES-CBC") {
    return EVP_des_cbc();
  } else if (name == "DES-ECB") {
    return EVP_des_ecb();
  } else if (name == "DES-EDE") {
    return EVP_des_ede();
  } else if (name == "DES-EDE3") {
    return EVP_des_ede3();
  } else if (name == "DES-EDE-CBC") {
    return EVP_des_ede_cbc();
  } else if (name == "DES-EDE3-CBC") {
    return EVP_des_ede3_cbc();
  } else if (name == "RC4") {
    return EVP_rc4();
  } else if (name == "AES-128-ECB") {
    return EVP_aes_128_ecb();
  } else if (name == "AES-256-ECB") {
    return EVP_aes_256_ecb();
  } else if (name == "AES-128-CBC") {
    return EVP_aes_128_cbc();
  } else if (name == "AES-128-GCM") {
    return EVP_aes_128_gcm();
  } else if (name == "AES-128-OFB") {
    return EVP_aes_128_ofb();
  } else if (name == "AES-192-CBC") {
    return EVP_aes_192_cbc();
  } else if (name == "AES-192-CTR") {
    return EVP_aes_192_ctr();
  } else if (name == "AES-192-ECB") {
    return EVP_aes_192_ecb();
  } else if (name == "AES-192-GCM") {
    return EVP_aes_192_gcm();
  } else if (name == "AES-192-OFB") {
    return EVP_aes_192_ofb();
  } else if (name == "AES-256-CBC") {
    return EVP_aes_256_cbc();
  } else if (name == "AES-128-CTR") {
    return EVP_aes_128_ctr();
  } else if (name == "AES-256-CTR") {
    return EVP_aes_256_ctr();
  } else if (name == "AES-256-GCM") {
    return EVP_aes_256_gcm();
  } else if (name == "AES-256-OFB") {
    return EVP_aes_256_ofb();
  } else if (name == "AES-128-CCM") {
    return EVP_aes_128_ccm();
  } else if (name == "AES-192-CCM") {
    return EVP_aes_192_ccm();
  } else if (name == "AES-256-CCM") {
    return EVP_aes_256_ccm();
  }
  return nullptr;
}

enum class Operation {
  // kBoth tests both encryption and decryption.
  kBoth,
  // kEncrypt tests encryption. The result of encryption should always
  // successfully decrypt, so this should only be used if the test file has a
  // matching decrypt-only vector.
  kEncrypt,
  // kDecrypt tests decryption. This should only be used if the test file has a
  // matching encrypt-only input, or if multiple ciphertexts are valid for
  // a given plaintext and this is a non-canonical ciphertext.
  kDecrypt,
  // kInvalidDecrypt tests decryption and expects it to fail, e.g. due to
  // invalid tag or padding.
  kInvalidDecrypt,
};

static const char *OperationToString(Operation op) {
  switch (op) {
    case Operation::kBoth:
      return "Both";
    case Operation::kEncrypt:
      return "Encrypt";
    case Operation::kDecrypt:
      return "Decrypt";
    case Operation::kInvalidDecrypt:
      return "InvalidDecrypt";
  }
  abort();
}

// MaybeCopyCipherContext, if |copy| is true, replaces |*ctx| with a, hopefully
// equivalent, copy of it.
static bool MaybeCopyCipherContext(bool copy,
                                   bssl::UniquePtr<EVP_CIPHER_CTX> *ctx) {
  if (!copy) {
    return true;
  }
  bssl::UniquePtr<EVP_CIPHER_CTX> ctx2(EVP_CIPHER_CTX_new());
  if (!ctx2 || !EVP_CIPHER_CTX_copy(ctx2.get(), ctx->get())) {
    return false;
  }
  *ctx = std::move(ctx2);
  return true;
}

static void TestCipherAPI(const EVP_CIPHER *cipher, Operation op, bool padding,
                          bool copy, bool in_place, bool use_evp_cipher,
                          size_t chunk_size, bssl::Span<const uint8_t> key,
                          bssl::Span<const uint8_t> iv,
                          bssl::Span<const uint8_t> plaintext,
                          bssl::Span<const uint8_t> ciphertext,
                          bssl::Span<const uint8_t> aad,
                          bssl::Span<const uint8_t> tag) {
  bool encrypt = op == Operation::kEncrypt;
  bool is_custom_cipher =
      EVP_CIPHER_flags(cipher) & EVP_CIPH_FLAG_CUSTOM_CIPHER;
  bssl::Span<const uint8_t> in = encrypt ? plaintext : ciphertext;
  bssl::Span<const uint8_t> expected = encrypt ? ciphertext : plaintext;
  bool is_aead = EVP_CIPHER_flags(cipher) & EVP_CIPH_FLAG_AEAD_CIPHER;
  bool is_ccm = EVP_CIPHER_mode(cipher) == EVP_CIPH_CCM_MODE;

  // Some |EVP_CIPHER|s take a variable-length key, and need to first be
  // configured with the key length, which requires configuring the cipher.
  bssl::UniquePtr<EVP_CIPHER_CTX> ctx(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(ctx);
  ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), cipher, /*engine=*/nullptr,
                                /*key=*/nullptr, /*iv=*/nullptr,
                                encrypt ? 1 : 0));
  ASSERT_TRUE(EVP_CIPHER_CTX_set_key_length(ctx.get(), key.size()));
  if (!padding) {
    ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
  }

  // Configure the key.
  ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
  ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), /*cipher=*/nullptr,
                                /*engine=*/nullptr, key.data(), /*iv=*/nullptr,
                                /*enc=*/-1));

  // Configure the IV to run the actual operation. Callers that wish to use a
  // key for multiple, potentially concurrent, operations will likely copy at
  // this point. The |EVP_CIPHER_CTX| API uses the same type to represent a
  // pre-computed key schedule and a streaming operation.
  ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
  if (is_aead) {
    ASSERT_LE(iv.size(), size_t{INT_MAX});
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IVLEN,
                                    static_cast<int>(iv.size()), nullptr));
    ASSERT_EQ(EVP_CIPHER_CTX_iv_length(ctx.get()), iv.size());
  } else {
    ASSERT_EQ(iv.size(), EVP_CIPHER_CTX_iv_length(ctx.get()));
  }
  // CCM needs tag length (M) set via EVP_CTRL_AEAD_SET_TAG during encryption.
  if ((is_aead && !encrypt) || is_ccm) {
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG,
                                    tag.size(), encrypt ? nullptr
                                                        : const_cast<uint8_t *>(tag.data())));
  }
  ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), /*cipher=*/nullptr,
                                /*engine=*/nullptr,
                                /*key=*/nullptr, iv.data(), /*enc=*/-1));

  // CCM requires the full length of the plaintext to be known ahead of time.
  if (is_ccm) {
    int len;
    if (use_evp_cipher) {
      len = EVP_Cipher(ctx.get(), nullptr, nullptr, in.size());
    } else {
      ASSERT_TRUE(EVP_CipherUpdate(ctx.get(), nullptr, &len, nullptr,
                                   in.size()));
    }
    ASSERT_EQ(len, (int) in.size());
  }

  // Note: the deprecated |EVP_CIPHER|-based AEAD API is sensitive to whether
  // parameters are NULL, so it is important to skip the |in| and |aad|
  // |EVP_CipherUpdate| calls when empty.
  while (!aad.empty()) {
    size_t todo =
        chunk_size == 0 ? aad.size() : std::min(aad.size(), chunk_size);
    if (use_evp_cipher) {
      // AEADs always use the "custom cipher" return value convention. Passing a
      // null output pointer triggers the AAD logic.
      ASSERT_TRUE(is_custom_cipher);
      ASSERT_EQ(static_cast<int>(todo),
                EVP_Cipher(ctx.get(), nullptr, aad.data(), todo));
    } else {
      int len;
      ASSERT_TRUE(EVP_CipherUpdate(ctx.get(), nullptr, &len, aad.data(), todo));
      // Although it doesn't output anything, |EVP_CipherUpdate| should claim to
      // output the input length.
      EXPECT_EQ(len, static_cast<int>(todo));
    }
    aad = aad.subspan(todo);
  }

  // Set up the output buffer.
  size_t max_out = in.size();
  size_t block_size = EVP_CIPHER_CTX_block_size(ctx.get());
  if (block_size > 1 &&
      (EVP_CIPHER_CTX_flags(ctx.get()) & EVP_CIPH_NO_PADDING) == 0 &&
      EVP_CIPHER_CTX_encrypting(ctx.get())) {
    max_out += block_size - (max_out % block_size);
  }
  std::vector<uint8_t> result;
  max_out ? result.resize(max_out) : result.reserve(1);
  if (in_place) {
    std::copy(in.begin(), in.end(), result.begin());
    in = bssl::MakeConstSpan(result).first(in.size());
  }

  // An idiosyncrasy of OpenSSL's AES-CCM implementation is that it checks the
  // tag during the one and only |EVP_CipherUpdate| so we have to handle that.
  bool is_invalid_ccm = is_ccm && op == Operation::kInvalidDecrypt;

  size_t total = 0;
  int len;
  do {
    size_t todo = chunk_size == 0 ? in.size() : std::min(in.size(), chunk_size);
    EXPECT_LE(todo, static_cast<size_t>(INT_MAX));
    ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
    if (use_evp_cipher) {
      // |EVP_Cipher| sometimes returns the number of bytes written, or -1 on
      // error, and sometimes 1 or 0, implicitly writing |in_len| bytes.
      if (is_custom_cipher) {
        len = EVP_Cipher(ctx.get(), result.data() + total, in.data(), todo);
        if (is_invalid_ccm) {
          ASSERT_EQ(len, -1);
          break;
        }
      } else {
        ASSERT_EQ(
            1, EVP_Cipher(ctx.get(), result.data() + total, in.data(), todo));
        len = static_cast<int>(todo);
      }
    } else {
      int expected_ret = is_invalid_ccm ? 0 : 1;
      ASSERT_EQ(expected_ret, EVP_CipherUpdate(ctx.get(), result.data() + total,
                                               &len, in.data(),
                                               static_cast<int>(todo)));
    }
    ASSERT_GE(len, 0);
    total += static_cast<size_t>(len);
    in = in.subspan(todo);
  } while (!in.empty());
  len = -1;
  if (op == Operation::kInvalidDecrypt) {
    if (use_evp_cipher) {
      // Only the "custom cipher" return value convention can report failures.
      // Passing all nulls should act like |EVP_CipherFinal_ex|.
      ASSERT_TRUE(is_custom_cipher);
      int expected_ret = is_ccm ? 0 : -1;
      EXPECT_EQ(expected_ret, EVP_Cipher(ctx.get(), result.data() + total,
                                         nullptr, 0));
    } else {
      // Invalid padding and invalid tags all appear as a failed
      // |EVP_CipherFinal_ex|. In CCM, this happens in |EVP_CipherUpdate|.
      int expected_ret = is_ccm ? 1 : 0;
      EXPECT_EQ(expected_ret, EVP_CipherFinal_ex(ctx.get(),
                                                 result.data() + total, &len));
    }
  } else {
    if (use_evp_cipher) {
      if (is_custom_cipher) {
        // Only the "custom cipher" convention has an |EVP_CipherFinal_ex|
        // equivalent.
        len = EVP_Cipher(ctx.get(), result.data() + total, nullptr, 0);
      } else {
        len = 0;
      }
    } else {
      ASSERT_TRUE(EVP_CipherFinal_ex(ctx.get(), result.data() + total, &len));
    }
    ASSERT_GE(len, 0);
    total += static_cast<size_t>(len);
    result.resize(total);
    EXPECT_EQ(Bytes(expected), Bytes(result));
    if (encrypt && is_aead) {
      uint8_t rtag[16];
      ASSERT_LE(tag.size(), sizeof(rtag));
      ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
      ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_GET_TAG,
                                      tag.size(), rtag));
      EXPECT_EQ(Bytes(tag), Bytes(rtag, tag.size()));
    }
  }
}

static void TestLowLevelAPI(
    const EVP_CIPHER *cipher, Operation op, bool in_place, size_t chunk_size,
    bssl::Span<const uint8_t> key, bssl::Span<const uint8_t> iv,
    bssl::Span<const uint8_t> plaintext, bssl::Span<const uint8_t> ciphertext) {
  bool encrypt = op == Operation::kEncrypt;
  bssl::Span<const uint8_t> in = encrypt ? plaintext : ciphertext;
  bssl::Span<const uint8_t> expected = encrypt ? ciphertext : plaintext;
  int nid = EVP_CIPHER_nid(cipher);
  bool is_ctr = nid == NID_aes_128_ctr || nid == NID_aes_192_ctr ||
                nid == NID_aes_256_ctr;
  bool is_cbc = nid == NID_aes_128_cbc || nid == NID_aes_192_cbc ||
                nid == NID_aes_256_cbc;
  bool is_ofb = nid == NID_aes_128_ofb128 || nid == NID_aes_192_ofb128 ||
                nid == NID_aes_256_ofb128;
  if (!is_ctr && !is_cbc && !is_ofb) {
    return;
  }

  // Invalid ciphertexts are not possible in any of the ciphers where this API
  // applies.
  ASSERT_NE(op, Operation::kInvalidDecrypt);

  AES_KEY aes;
  if (encrypt || !is_cbc) {
    ASSERT_EQ(0, AES_set_encrypt_key(key.data(), key.size() * 8, &aes));
  } else {
    ASSERT_EQ(0, AES_set_decrypt_key(key.data(), key.size() * 8, &aes));
  }

  std::vector<uint8_t> result;
  if (in_place) {
    result.assign(in.begin(), in.end());
  } else {
    result.resize(expected.size());
  }
  bssl::Span<uint8_t> out = bssl::MakeSpan(result);
  // Input and output sizes for all the low-level APIs should match.
  ASSERT_EQ(in.size(), out.size());

  // The low-level APIs all use block-size IVs.
  ASSERT_EQ(iv.size(), size_t{AES_BLOCK_SIZE});
  uint8_t ivec[AES_BLOCK_SIZE];
  OPENSSL_memcpy(ivec, iv.data(), iv.size());

  if (is_ctr) {
    unsigned num = 0;
    uint8_t ecount_buf[AES_BLOCK_SIZE];
    if (chunk_size == 0) {
      AES_ctr128_encrypt(in.data(), out.data(), in.size(), &aes, ivec,
                         ecount_buf, &num);
    } else {
      do {
        size_t todo = std::min(in.size(), chunk_size);
        AES_ctr128_encrypt(in.data(), out.data(), todo, &aes, ivec, ecount_buf,
                           &num);
        in = in.subspan(todo);
        out = out.subspan(todo);
      } while (!in.empty());
    }
    EXPECT_EQ(Bytes(expected), Bytes(result));
  } else if (is_cbc && chunk_size % AES_BLOCK_SIZE == 0) {
    // Note |AES_cbc_encrypt| requires block-aligned chunks.
    if (chunk_size == 0) {
      AES_cbc_encrypt(in.data(), out.data(), in.size(), &aes, ivec, encrypt);
    } else {
      do {
        size_t todo = std::min(in.size(), chunk_size);
        AES_cbc_encrypt(in.data(), out.data(), todo, &aes, ivec, encrypt);
        in = in.subspan(todo);
        out = out.subspan(todo);
      } while (!in.empty());
    }
    EXPECT_EQ(Bytes(expected), Bytes(result));
  } else if (is_ofb) {
    int num = 0;
    if (chunk_size == 0) {
      AES_ofb128_encrypt(in.data(), out.data(), in.size(), &aes, ivec, &num);
    } else {
      do {
        size_t todo = std::min(in.size(), chunk_size);
        AES_ofb128_encrypt(in.data(), out.data(), todo, &aes, ivec, &num);
        in = in.subspan(todo);
        out = out.subspan(todo);
      } while (!in.empty());
    }
    EXPECT_EQ(Bytes(expected), Bytes(result));
  }
}

static void TestCipher(const EVP_CIPHER *cipher, Operation input_op,
                       bool padding, bssl::Span<const uint8_t> key,
                       bssl::Span<const uint8_t> iv,
                       bssl::Span<const uint8_t> plaintext,
                       bssl::Span<const uint8_t> ciphertext,
                       bssl::Span<const uint8_t> aad,
                       bssl::Span<const uint8_t> tag) {
  size_t block_size = EVP_CIPHER_block_size(cipher);
  bool is_ccm = EVP_CIPHER_mode(cipher) == EVP_CIPH_CCM_MODE;
  std::vector<Operation> ops;
  if (input_op == Operation::kBoth) {
    ops = {Operation::kEncrypt, Operation::kDecrypt};
  } else {
    ops = {input_op};
  }
  for (Operation op : ops) {
    SCOPED_TRACE(OperationToString(op));
    // Zero indicates a single-shot API.
    static const size_t kChunkSizes[] = {0,  1,  2,  5,  7,  8,  9,  15, 16,
                                         17, 31, 32, 33, 63, 64, 65, 512};
    for (size_t chunk_size : kChunkSizes) {
      SCOPED_TRACE(chunk_size);
      if (chunk_size > plaintext.size() && chunk_size > ciphertext.size() &&
          chunk_size > aad.size()) {
        continue;
      }
      // CCM only supports single-shot operations.
      if (is_ccm && chunk_size != 0) {
        continue;
      }
      for (bool in_place : {false, true}) {
        SCOPED_TRACE(in_place);
        for (bool copy : {false, true}) {
          SCOPED_TRACE(copy);
          TestCipherAPI(cipher, op, padding, copy, in_place,
                        /*use_evp_cipher=*/false, chunk_size, key, iv,
                        plaintext, ciphertext, aad, tag);
          if (!padding && chunk_size % block_size == 0) {
            TestCipherAPI(cipher, op, padding, copy, in_place,
                          /*use_evp_cipher=*/true, chunk_size, key, iv,
                          plaintext, ciphertext, aad, tag);
          }
        }
        if (!padding) {
          TestLowLevelAPI(cipher, op, in_place, chunk_size, key, iv, plaintext,
                          ciphertext);
        }
      }
    }
  }
}

static void CipherFileTest(FileTest *t) {
  std::string cipher_str;
  ASSERT_TRUE(t->GetAttribute(&cipher_str, "Cipher"));
  const EVP_CIPHER *cipher = GetCipher(cipher_str);
  ASSERT_TRUE(cipher);

  std::vector<uint8_t> key, iv, plaintext, ciphertext, aad, tag;
  // Force an allocation of the underlying data-store so that v.data() is
  // non-NULL even for empty test vectors.
  plaintext.reserve(1);
  ciphertext.reserve(1);
  ASSERT_TRUE(t->GetBytes(&key, "Key"));
  ASSERT_TRUE(t->GetBytes(&plaintext, "Plaintext"));
  ASSERT_TRUE(t->GetBytes(&ciphertext, "Ciphertext"));
  if (EVP_CIPHER_iv_length(cipher) > 0) {
    ASSERT_TRUE(t->GetBytes(&iv, "IV"));
  }
  if (EVP_CIPHER_flags(cipher) & EVP_CIPH_FLAG_AEAD_CIPHER) {
    ASSERT_TRUE(t->GetBytes(&aad, "AAD"));
    ASSERT_TRUE(t->GetBytes(&tag, "Tag"));
  }

  Operation op = Operation::kBoth;
  if (t->HasAttribute("Operation")) {
    const std::string &str = t->GetAttributeOrDie("Operation");
    if (str == "Encrypt" || str == "ENCRYPT") {
      op = Operation::kEncrypt;
    } else if (str == "Decrypt" || str == "DECRYPT") {
      op = Operation::kDecrypt;
    } else if (str == "InvalidDecrypt") {
      op = Operation::kInvalidDecrypt;
    } else {
      FAIL() << "Unknown operation: " << str;
    }
  }

  TestCipher(cipher, op, /*padding=*/false, key, iv, plaintext, ciphertext, aad,
             tag);
}

TEST(CipherTest, TestVectors) {
  FileTestGTest("crypto/cipher_extra/test/cipher_tests.txt", CipherFileTest);
}

TEST(CipherTest, AES_CCM) {
  FileTestGTest("crypto/cipher_extra/test/aes_ccm_test.txt", CipherFileTest);
}

TEST(CipherTest, CAVP_AES_128_CBC) {
  FileTestGTest("crypto/cipher_extra/test/nist_cavp/aes_128_cbc.txt",
                CipherFileTest);
}

TEST(CipherTest, CAVP_AES_128_CTR) {
  FileTestGTest("crypto/cipher_extra/test/nist_cavp/aes_128_ctr.txt",
                CipherFileTest);
}

TEST(CipherTest, CAVP_AES_192_CBC) {
  FileTestGTest("crypto/cipher_extra/test/nist_cavp/aes_192_cbc.txt",
                CipherFileTest);
}

TEST(CipherTest, CAVP_AES_192_CTR) {
  FileTestGTest("crypto/cipher_extra/test/nist_cavp/aes_192_ctr.txt",
                CipherFileTest);
}

TEST(CipherTest, CAVP_AES_256_CBC) {
  FileTestGTest("crypto/cipher_extra/test/nist_cavp/aes_256_cbc.txt",
                CipherFileTest);
}

TEST(CipherTest, CAVP_AES_256_CTR) {
  FileTestGTest("crypto/cipher_extra/test/nist_cavp/aes_256_ctr.txt",
                CipherFileTest);
}

TEST(CipherTest, CAVP_TDES_CBC) {
  FileTestGTest("crypto/cipher_extra/test/nist_cavp/tdes_cbc.txt",
                CipherFileTest);
}

TEST(CipherTest, CAVP_TDES_ECB) {
  FileTestGTest("crypto/cipher_extra/test/nist_cavp/tdes_ecb.txt",
                CipherFileTest);
}

struct AeadCipherParams {
  const char name[40];
  const EVP_CIPHER *(*func)(void);
  const char *test_vectors;
};

static const struct AeadCipherParams AeadCiphers[] = {
  {"ChaCha20Poly1305", EVP_chacha20_poly1305, "chacha20_poly1305_tests.txt"},
  {"AES_128_CCM_BLUETOOTH", EVP_aes_128_ccm, "aes_128_ccm_bluetooth_tests.txt"},
  {"AES_128_CCM_BLUETOOTH_8", EVP_aes_128_ccm,
   "aes_128_ccm_bluetooth_8_tests.txt"},
  {"AES_128_CCM_Matter", EVP_aes_128_ccm, "aes_128_ccm_matter_tests.txt"},
};

class AeadCipherTest : public testing::TestWithParam<AeadCipherParams> {
public:
  const EVP_CIPHER *getTestCipher() {
    return GetParam().func();
  }
};

INSTANTIATE_TEST_SUITE_P(All, AeadCipherTest, testing::ValuesIn(AeadCiphers),
                         [](const testing::TestParamInfo<AeadCipherParams> &params)
                         -> std::string { return params.param.name; });

TEST_P(AeadCipherTest, TestVector) {
  std::string test_vectors = "crypto/cipher_extra/test/";
  test_vectors += GetParam().test_vectors;
  FileTestGTest(test_vectors.c_str(), [&](FileTest *t) {
    const EVP_CIPHER *cipher = getTestCipher();
    ASSERT_TRUE(cipher);

    std::vector<uint8_t> key, iv, plaintext, ciphertext, aad, tag;
    ASSERT_TRUE(t->GetBytes(&key, "KEY"));
    ASSERT_TRUE(t->GetBytes(&plaintext, "IN"));
    ASSERT_TRUE(t->GetBytes(&ciphertext, "CT"));
    if (EVP_CIPHER_iv_length(cipher) > 0) {
      ASSERT_TRUE(t->GetBytes(&iv, "NONCE"));
    }
    ASSERT_TRUE(EVP_CIPHER_flags(cipher) & EVP_CIPH_FLAG_AEAD_CIPHER);
    ASSERT_TRUE(t->GetBytes(&aad, "AD"));
    ASSERT_TRUE(t->GetBytes(&tag, "TAG"));

    Operation op = Operation::kBoth;
    TestCipher(cipher, op, /*padding=*/false, key, iv, plaintext, ciphertext,
               aad, tag);
  });
}

TEST(CipherTest, ChaCha20Poly1305GetTag) {
  // From crypto/cipher_extra/test/chacha20_poly1305_tests.txt.
  const uint8_t kKey[32] = {0xbc, 0xb2, 0x63, 0x9b, 0xf9, 0x89, 0xc6, 0x25,
                            0x1b, 0x29, 0xbf, 0x38, 0xd3, 0x9a, 0x9b, 0xdc,
                            0xe7, 0xc5, 0x5f, 0x4b, 0x2a, 0xc1, 0x2a, 0x39,
                            0xc8, 0xa3, 0x7b, 0x5d, 0x0a, 0x5c, 0xc2, 0xb5};
  const uint8_t kIV[12] = {0x00, 0x00, 0x00, 0x00, 0x1e, 0x8b,
                           0x4c, 0x51, 0x0f, 0x5c, 0xa0, 0x83};
  const uint8_t kPlaintext[] = {0x8c, 0x84, 0x19, 0xbc, 0x27};
  const uint8_t kAAD[] = {0x34, 0xab, 0x88, 0xc2, 0x65};
  const uint8_t kCiphertext[] = {0x1a, 0x7c, 0x2f, 0x33, 0xf5};
  const uint8_t kTag[16] = {0x2a, 0x63, 0x87, 0x6a, 0x88, 0x7f, 0x4f, 0x08,
                            0x0c, 0x9d, 0xf4, 0x18, 0x81, 0x3f, 0xc1, 0xfd};

  const auto expect_no_tag = [](EVP_CIPHER_CTX *ctx) {
    const std::vector<uint8_t> canary(16, 0xaa);
    std::vector<uint8_t> tag = canary;
    EXPECT_EQ(0, EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, tag.size(),
                                     tag.data()));
    EXPECT_EQ(Bytes(canary), Bytes(tag));
  };

  enum class Reinit { kKeepCipher, kSetCipher, kCtrlInit, kNullInit };
  for (bool copy : {false, true}) {
    SCOPED_TRACE(copy);
    for (Reinit reinit : {Reinit::kKeepCipher, Reinit::kSetCipher,
                          Reinit::kCtrlInit, Reinit::kNullInit}) {
      SCOPED_TRACE(static_cast<int>(reinit));
      bssl::UniquePtr<EVP_CIPHER_CTX> ctx(EVP_CIPHER_CTX_new());
      ASSERT_TRUE(ctx);
      for (int message = 0; message < 2; message++) {
        SCOPED_TRACE(message);
        if (message != 0 && reinit == Reinit::kCtrlInit) {
          ASSERT_TRUE(
              EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_INIT, 0, nullptr));
          expect_no_tag(ctx.get());
        } else if (message != 0 && reinit == Reinit::kNullInit) {
          ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), nullptr, nullptr, nullptr,
                                         nullptr));
          expect_no_tag(ctx.get());
        }
        const EVP_CIPHER *cipher = message == 0 || reinit == Reinit::kSetCipher
                                       ? EVP_chacha20_poly1305()
                                       : nullptr;
        ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), cipher, nullptr, kKey, kIV));
        expect_no_tag(ctx.get());
        ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
        expect_no_tag(ctx.get());

        int len;
        ASSERT_TRUE(
            EVP_EncryptUpdate(ctx.get(), nullptr, &len, kAAD, sizeof(kAAD)));
        expect_no_tag(ctx.get());
        uint8_t ciphertext[sizeof(kPlaintext)];
        ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), ciphertext, &len, kPlaintext,
                                      sizeof(kPlaintext)));
        ASSERT_EQ(len, static_cast<int>(sizeof(kPlaintext)));
        EXPECT_EQ(Bytes(kCiphertext), Bytes(ciphertext));
        ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
        expect_no_tag(ctx.get());

        ASSERT_TRUE(EVP_EncryptFinal_ex(ctx.get(), nullptr, &len));
        ASSERT_EQ(len, 0);
        ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
        for (size_t tag_len = 1; tag_len <= sizeof(kTag); tag_len++) {
          uint8_t tag[sizeof(kTag)];
          ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_GET_TAG,
                                          tag_len, tag));
          EXPECT_EQ(Bytes(kTag, tag_len), Bytes(tag, tag_len));
        }
      }
    }
  }
}

TEST(CipherTest, ChaCha20Poly1305RequiresKeyNonceAndTag) {
  // From crypto/cipher_extra/test/chacha20_poly1305_tests.txt.
  const uint8_t kKey[32] = {0xbc, 0xb2, 0x63, 0x9b, 0xf9, 0x89, 0xc6, 0x25,
                            0x1b, 0x29, 0xbf, 0x38, 0xd3, 0x9a, 0x9b, 0xdc,
                            0xe7, 0xc5, 0x5f, 0x4b, 0x2a, 0xc1, 0x2a, 0x39,
                            0xc8, 0xa3, 0x7b, 0x5d, 0x0a, 0x5c, 0xc2, 0xb5};
  const uint8_t kIV[12] = {0x00, 0x00, 0x00, 0x00, 0x1e, 0x8b,
                           0x4c, 0x51, 0x0f, 0x5c, 0xa0, 0x83};
  const uint8_t kPlaintext[] = {0x8c, 0x84, 0x19, 0xbc, 0x27};
  const uint8_t kAAD[] = {0x34, 0xab, 0x88, 0xc2, 0x65};
  const uint8_t kCiphertext[] = {0x1a, 0x7c, 0x2f, 0x33, 0xf5};
  const uint8_t kTag[16] = {0x2a, 0x63, 0x87, 0x6a, 0x88, 0x7f, 0x4f, 0x08,
                            0x0c, 0x9d, 0xf4, 0x18, 0x81, 0x3f, 0xc1, 0xfd};

  // Encrypts one message on an already-initialized |ctx| and checks the result
  // against the test vector.
  const auto encrypt = [&](EVP_CIPHER_CTX *ctx) {
    int len;
    ASSERT_TRUE(EVP_EncryptUpdate(ctx, nullptr, &len, kAAD, sizeof(kAAD)));
    uint8_t ciphertext[sizeof(kPlaintext)];
    ASSERT_TRUE(EVP_EncryptUpdate(ctx, ciphertext, &len, kPlaintext,
                                  sizeof(kPlaintext)));
    EXPECT_EQ(Bytes(kCiphertext), Bytes(ciphertext));
    ASSERT_TRUE(EVP_EncryptFinal_ex(ctx, nullptr, &len));
    uint8_t tag[sizeof(kTag)];
    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, sizeof(tag), tag));
    EXPECT_EQ(Bytes(kTag), Bytes(tag));
  };

  const auto expect_update_fails = [&](EVP_CIPHER_CTX *ctx) {
    ERR_clear_error();
    int len;
    uint8_t out[sizeof(kPlaintext)];
    EXPECT_FALSE(EVP_CipherUpdate(ctx, out, &len, kPlaintext,
                                  sizeof(kPlaintext)));
    EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_CIPHER,
                            CIPHER_R_INPUT_NOT_INITIALIZED));
  };
  const auto expect_final_fails = [](EVP_CIPHER_CTX *ctx) {
    ERR_clear_error();
    int len;
    EXPECT_FALSE(EVP_CipherFinal_ex(ctx, nullptr, &len));
    EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_CIPHER,
                            CIPHER_R_INPUT_NOT_INITIALIZED));
  };

  // The cipher must not run without both a key and a nonce.
  for (int enc : {0, 1}) {
    SCOPED_TRACE(enc);
    for (bool set_key : {false, true}) {
      SCOPED_TRACE(set_key);
      for (bool set_iv : {false, true}) {
        SCOPED_TRACE(set_iv);
        if (set_key && set_iv) {
          continue;
        }
        bssl::ScopedEVP_CIPHER_CTX ctx;
        ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), EVP_chacha20_poly1305(),
                                      nullptr, set_key ? kKey : nullptr,
                                      set_iv ? kIV : nullptr, enc));
        expect_update_fails(ctx.get());
        ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), nullptr, nullptr,
                                      set_key ? kKey : nullptr,
                                      set_iv ? kIV : nullptr, enc));
        expect_final_fails(ctx.get());
      }
    }
  }

  // Each message consumes the nonce, however the context is reinitialized.
  enum class Reinit { kNone, kNull, kKeyOnly, kCtrlInit };
  for (Reinit reinit :
       {Reinit::kNone, Reinit::kNull, Reinit::kKeyOnly, Reinit::kCtrlInit}) {
    SCOPED_TRACE(static_cast<int>(reinit));
    for (bool mid_message : {false, true}) {
      SCOPED_TRACE(mid_message);
      bssl::ScopedEVP_CIPHER_CTX ctx;
      ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), EVP_chacha20_poly1305(),
                                     nullptr, kKey, kIV));
      if (mid_message) {
        int len;
        uint8_t ciphertext[sizeof(kPlaintext)];
        ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), ciphertext, &len, kPlaintext,
                                      sizeof(kPlaintext)));
      } else {
        encrypt(ctx.get());
      }
      switch (reinit) {
        case Reinit::kNone:
          break;
        case Reinit::kNull:
          ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), nullptr, nullptr, nullptr,
                                         nullptr));
          break;
        case Reinit::kKeyOnly:
          ASSERT_TRUE(
              EVP_EncryptInit_ex(ctx.get(), nullptr, nullptr, kKey, nullptr));
          break;
        case Reinit::kCtrlInit:
          ASSERT_TRUE(
              EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_INIT, 0, nullptr));
          ASSERT_TRUE(
              EVP_EncryptInit_ex(ctx.get(), nullptr, nullptr, kKey, nullptr));
          break;
      }
      if (reinit == Reinit::kNone) {
        int len;
        if (mid_message) {
          // The message is still in progress, so it may be finished.
          ASSERT_TRUE(EVP_EncryptFinal_ex(ctx.get(), nullptr, &len));
        }
        // Finalizing again is a no-op rather than a new message, so the tag
        // is unchanged.
        uint8_t tag[sizeof(kTag)];
        ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_GET_TAG,
                                        sizeof(tag), tag));
        ASSERT_TRUE(EVP_EncryptFinal_ex(ctx.get(), nullptr, &len));
        EXPECT_EQ(0, len);
        uint8_t tag2[sizeof(kTag)];
        ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_GET_TAG,
                                        sizeof(tag2), tag2));
        EXPECT_EQ(Bytes(tag), Bytes(tag2));
      } else {
        // |Final| is checked before |Update| because a failed
        // |EVP_CipherUpdate| poisons |ctx| until the next initialization.
        expect_final_fails(ctx.get());
      }
      // No further message may use the nonce.
      expect_update_fails(ctx.get());

      // Setting a nonce again allows another message. (The cipher cannot
      // detect a repeated nonce value; this reuses |kIV| only to check the
      // output against the test vector.)
      ASSERT_TRUE(
          EVP_EncryptInit_ex(ctx.get(), nullptr, nullptr, kKey, kIV));
      encrypt(ctx.get());
    }
  }

  // Decryption must fail if no tag was set, even for an authentic message.
  for (bool tamper : {false, true}) {
    SCOPED_TRACE(tamper);
    uint8_t ciphertext[sizeof(kCiphertext)];
    OPENSSL_memcpy(ciphertext, kCiphertext, sizeof(ciphertext));
    if (tamper) {
      ciphertext[0] ^= 1;
    }
    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), EVP_chacha20_poly1305(), nullptr,
                                   kKey, kIV));
    int len;
    ASSERT_TRUE(
        EVP_DecryptUpdate(ctx.get(), nullptr, &len, kAAD, sizeof(kAAD)));
    uint8_t plaintext[sizeof(kPlaintext)];
    ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), plaintext, &len, ciphertext,
                                  sizeof(ciphertext)));
    ERR_clear_error();
    EXPECT_FALSE(EVP_DecryptFinal_ex(ctx.get(), nullptr, &len));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_CIPHER, CIPHER_R_BAD_DECRYPT));

    // Setting the tag afterwards must not verify the message after the fact,
    // and a failed verification must not succeed on retry.
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG,
                                    sizeof(kTag), const_cast<uint8_t *>(kTag)));
    EXPECT_FALSE(EVP_DecryptFinal_ex(ctx.get(), nullptr, &len));
    EXPECT_FALSE(EVP_DecryptFinal_ex(ctx.get(), nullptr, &len));
  }

  // The tag may still be set before the key and nonce.
  bssl::ScopedEVP_CIPHER_CTX ctx;
  ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), EVP_chacha20_poly1305(), nullptr,
                                 nullptr, nullptr));
  ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG,
                                  sizeof(kTag), const_cast<uint8_t *>(kTag)));
  ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), nullptr, nullptr, kKey, kIV));
  int len;
  ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), nullptr, &len, kAAD, sizeof(kAAD)));
  uint8_t plaintext[sizeof(kPlaintext)];
  ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), plaintext, &len, kCiphertext,
                                sizeof(kCiphertext)));
  EXPECT_EQ(Bytes(kPlaintext), Bytes(plaintext));
  EXPECT_TRUE(EVP_DecryptFinal_ex(ctx.get(), nullptr, &len));

  // Finalizing again remains successful, but setting a different tag must not
  // report it as verified.
  EXPECT_TRUE(EVP_DecryptFinal_ex(ctx.get(), nullptr, &len));
  uint8_t bad_tag[sizeof(kTag)];
  OPENSSL_memcpy(bad_tag, kTag, sizeof(bad_tag));
  bad_tag[0] ^= 1;
  ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG,
                                  sizeof(bad_tag), bad_tag));
  EXPECT_FALSE(EVP_DecryptFinal_ex(ctx.get(), nullptr, &len));
}

// Given a size_t, return true if it's valid. These hardcoded validators are
// necessary because the Wychefproof test vectors are not consistent about
// setting the right validity flags.
typedef bool(*validate_f)(size_t);

static void WycheproofFileTest(FileTest *t, std::vector<uint8_t> key,
  std::vector<uint8_t> iv, std::vector<uint8_t> msg, std::vector<uint8_t> ct,
  std::vector<uint8_t> aad, std::vector<uint8_t> tag, WycheproofResult result,
  const EVP_CIPHER *cipher, validate_f iv_validate, validate_f tag_validate) {
  std::unique_ptr<EVP_CIPHER_CTX, decltype(&EVP_CIPHER_CTX_free)> uctx(
          EVP_CIPHER_CTX_new(), EVP_CIPHER_CTX_free);
  EVP_CIPHER_CTX *ctx = uctx.get();
  ASSERT_TRUE(ctx);

  bool is_ccm = EVP_CIPHER_mode(cipher) == EVP_CIPH_CCM_MODE;
  bool valid_iv = iv_validate(iv.size());
  bool valid_tag = tag_validate(tag.size());

  // Initialize without the key/iv
  ASSERT_TRUE(EVP_EncryptInit_ex(ctx, cipher, NULL, NULL, NULL));

  // Set the IV size
  int res;
  res = EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_IVLEN, iv.size(), NULL);

  if (!valid_iv && !result.IsValid()) {
    // Check that we correctly reject the IV and skip.
    // Otherwise, the cipher will simply just use IV=0.
    ASSERT_EQ(res, 0);
    t->SkipCurrent();
    return;
  } else {
    ASSERT_EQ(res, 1);
  }

  // Set the tag size for CCM
  if (is_ccm) {
    res = EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_TAG, tag.size(),
                              nullptr);
    if (!valid_tag && !result.IsValid()) {
      ASSERT_FALSE(res);
      t->SkipCurrent();
      return;
    } else {
      ASSERT_TRUE(res);
    }
  }

  // Initialize with the key/iv
  ASSERT_TRUE(EVP_EncryptInit_ex(ctx, nullptr, nullptr, key.data(), iv.data()));

  // Set the message length for CCM
  int out_len = 0;
  if (is_ccm) {
    ASSERT_TRUE(EVP_CipherUpdate(ctx, nullptr, &out_len, nullptr, msg.size()));
    ASSERT_EQ(out_len, (int) msg.size());
  }

  // Insert AAD
  uint8_t junk_buf[1];
  uint8_t *in = aad.empty() ? junk_buf : aad.data();
  ASSERT_TRUE(EVP_EncryptUpdate(ctx, /*out*/ nullptr, &out_len, in, aad.size()));
  ASSERT_EQ(out_len, (int) aad.size());

  // Insert plaintext
  std::vector<uint8_t> computed_ct(ct.size());

  in = msg.empty() ? junk_buf : msg.data();
  uint8_t *out = computed_ct.empty() ? junk_buf : computed_ct.data();
  out_len = 0;
  ASSERT_TRUE(EVP_EncryptUpdate(ctx, out, &out_len, in, msg.size()));
  ASSERT_EQ(out_len, (int) msg.size());

  // Finish the cipher
  out_len = 0;
  out = computed_ct.empty() ?
          junk_buf : computed_ct.data() + computed_ct.size();
  ASSERT_TRUE(EVP_EncryptFinal(ctx, out, &out_len));
  ASSERT_EQ(out_len, 0);

  // Get the tag
  std::vector<uint8_t> computed_tag(tag.size());
  ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, tag.size(),
                            computed_tag.data()));

  // Initialize the decrypt context
  std::unique_ptr<EVP_CIPHER_CTX, decltype(&EVP_CIPHER_CTX_free)> udctx(
          EVP_CIPHER_CTX_new(), EVP_CIPHER_CTX_free);
  EVP_CIPHER_CTX *dctx = udctx.get();
  ASSERT_TRUE(dctx);
  ASSERT_TRUE(EVP_DecryptInit_ex(dctx, cipher, nullptr, nullptr, nullptr));

  // Set the CTRL parameters
  ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(dctx, EVP_CTRL_AEAD_SET_IVLEN, iv.size(),
                                  nullptr));
  ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(dctx, EVP_CTRL_AEAD_SET_TAG, tag.size(),
                                  tag.data()));

  // Initialize with the key/iv
  ASSERT_TRUE(EVP_DecryptInit_ex(dctx, NULL, NULL, key.data(), iv.data()));

  // Set the message length for CCM
  if (is_ccm) {
    ASSERT_TRUE(EVP_CipherUpdate(dctx, nullptr, &out_len, nullptr, msg.size()));
    ASSERT_EQ(out_len, (int) msg.size());
  }

  // Insert AAD
  out_len = 0;
  in = aad.empty() ? junk_buf : aad.data();
  ASSERT_TRUE(EVP_DecryptUpdate(dctx, NULL, &out_len, in, aad.size()));
  ASSERT_EQ(out_len, (int) aad.size());

  // Insert ciphertext
  std::vector<uint8_t> computed_pt(msg.size());
  in = ct.empty() ? junk_buf : ct.data();
  out_len = 0;
  bool is_invalid_ccm = is_ccm && !result.IsValid();
  int expected_res = is_invalid_ccm ? 0 : 1;
  res = EVP_DecryptUpdate(dctx, computed_pt.data(), &out_len, in, ct.size());
  ASSERT_EQ(expected_res, res);
  if (!is_invalid_ccm) {
    ASSERT_EQ((int) msg.size(), out_len);
  }

  // Finish decryption
  out_len = 0;
  out = computed_pt.empty() ?
          junk_buf : computed_pt.data() + computed_pt.size();
  expected_res = is_invalid_ccm ? 1 : result.IsValid() ? 1 : 0;
  res = EVP_DecryptFinal(dctx, out, &out_len);

  // Tag validation, a valid result should end with a valid tag
  ASSERT_EQ(expected_res, res);
  ASSERT_EQ(out_len, 0);

  // Valid results should match the KATs
  if (result.IsValid()) {
    ASSERT_EQ(Bytes(tag.data(), tag.size()),
              Bytes(computed_tag.data(), computed_tag.size()));
    ASSERT_EQ(Bytes(msg.data(), msg.size()),
              Bytes(computed_pt.data(), computed_pt.size()));
    ASSERT_EQ(Bytes(ct.data(), ct.size()),
              Bytes(computed_ct.data(), computed_ct.size()));
  }
}

// CipherUpdateAll runs |in| through |ctx| in its configured direction, with
// padding disabled. It returns false, leaving the error queue set, if the
// cipher fails.
static bool CipherUpdateAll(EVP_CIPHER_CTX *ctx, std::vector<uint8_t> *out,
                            const std::vector<uint8_t> &in) {
  // Key wrap writes eight bytes more than its input.
  out->resize(in.size() + 8);
  int len = 0;
  if (!EVP_CIPHER_CTX_set_padding(ctx, 0) ||
      !EVP_CipherUpdate(ctx, out->data(), &len, in.data(),
                        static_cast<int>(in.size()))) {
    return false;
  }
  out->resize(static_cast<size_t>(len));
  return true;
}

// Changing the direction of a context without a new key fails for the AES
// modes whose key schedule depends on the direction, and works for the others.
TEST(CipherTest, AESDirectionChangeWithoutKey) {
  struct {
    const EVP_CIPHER *cipher;
    bool same_schedule;
  } kTests[] = {
      {EVP_aes_128_ecb(), false},  {EVP_aes_192_ecb(), false},
      {EVP_aes_256_ecb(), false},  {EVP_aes_128_cbc(), false},
      {EVP_aes_192_cbc(), false},  {EVP_aes_256_cbc(), false},
      {EVP_aes_256_wrap(), false}, {EVP_aes_256_xts(), false},
      {EVP_aes_128_ctr(), true},   {EVP_aes_128_ofb(), true},
  };
  std::vector<uint8_t> key(64);
  for (size_t i = 0; i < key.size(); i++) {
    key[i] = static_cast<uint8_t>(i);
  }
  const uint8_t kIV[16] = {0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7,
                           0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff};
  const std::vector<uint8_t> plaintext(32, 0x42);

  for (const auto &t : kTests) {
    SCOPED_TRACE(EVP_CIPHER_nid(t.cipher));
    // Key wrap takes no IV here; it then uses the default one.
    const uint8_t *iv =
        EVP_CIPHER_mode(t.cipher) == EVP_CIPH_WRAP_MODE ? nullptr : kIV;

    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(
        EVP_EncryptInit_ex(ctx.get(), t.cipher, nullptr, key.data(), iv));
    std::vector<uint8_t> ciphertext;
    ASSERT_TRUE(CipherUpdateAll(ctx.get(), &ciphertext, plaintext));

    // Change to decryption without a new key.
    ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), nullptr, nullptr, nullptr, iv));
    std::vector<uint8_t> decrypted;
    if (t.same_schedule) {
      ASSERT_TRUE(CipherUpdateAll(ctx.get(), &decrypted, ciphertext));
      EXPECT_EQ(Bytes(plaintext), Bytes(decrypted));
      continue;
    }
    ERR_clear_error();
    EXPECT_FALSE(CipherUpdateAll(ctx.get(), &decrypted, ciphertext));
    EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_CIPHER,
                            CIPHER_R_INVALID_OPERATION));

    // Configuring the key with the direction works.
    ASSERT_TRUE(
        EVP_DecryptInit_ex(ctx.get(), nullptr, nullptr, key.data(), iv));
    ASSERT_TRUE(CipherUpdateAll(ctx.get(), &decrypted, ciphertext));
    EXPECT_EQ(Bytes(plaintext), Bytes(decrypted));
  }
}

// |EVP_Cipher| fails on a length that is not a multiple of the block size.
TEST(CipherTest, EVPCipherPartialBlock) {
  const uint8_t kKey[32] = {0};
  const uint8_t kIV[16] = {0};
  uint8_t in[33] = {0}, out[33];
  for (const EVP_CIPHER *cipher : {EVP_aes_128_ecb(), EVP_aes_128_cbc(),
                                   EVP_aes_256_cbc(), EVP_des_ede3_cbc()}) {
    SCOPED_TRACE(EVP_CIPHER_nid(cipher));
    const size_t block_size = EVP_CIPHER_block_size(cipher);
    for (int enc : {0, 1}) {
      SCOPED_TRACE(enc);
      bssl::ScopedEVP_CIPHER_CTX ctx;
      ASSERT_TRUE(
          EVP_CipherInit_ex(ctx.get(), cipher, nullptr, kKey, kIV, enc));
      EXPECT_EQ(1, EVP_Cipher(ctx.get(), out, in, 2 * block_size));
      for (size_t len : {size_t{1}, block_size - 1, block_size + 1}) {
        SCOPED_TRACE(len);
        ERR_clear_error();
        EXPECT_EQ(0, EVP_Cipher(ctx.get(), out, in, len));
        EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_CIPHER,
                                CIPHER_R_DATA_NOT_MULTIPLE_OF_BLOCK_LENGTH));
      }
    }
  }

  // Stream modes have a block size of one, so any length works.
  bssl::ScopedEVP_CIPHER_CTX ctx;
  ASSERT_TRUE(
      EVP_EncryptInit_ex(ctx.get(), EVP_aes_128_ctr(), nullptr, kKey, kIV));
  EXPECT_EQ(1, EVP_Cipher(ctx.get(), out, in, 17));
}

// The in-place uses that |EVP_EncryptUpdate| and |EVP_DecryptUpdate| document
// as supported give the same result as separate buffers.
TEST(CipherTest, InPlaceUpdate) {
  const uint8_t kKey[16] = {1};
  const uint8_t kIV[16] = {2};
  std::vector<uint8_t> plaintext(64);
  for (size_t i = 0; i < plaintext.size(); i++) {
    plaintext[i] = static_cast<uint8_t>(i);
  }

  // Encrypt, with padding, in two calls of whole blocks.
  std::vector<uint8_t> expected(plaintext.size() + 16), in_place = plaintext;
  in_place.resize(expected.size());
  int len1 = 0, len2 = 0, len3 = 0;
  bssl::ScopedEVP_CIPHER_CTX ctx;
  ASSERT_TRUE(
      EVP_EncryptInit_ex(ctx.get(), EVP_aes_128_cbc(), nullptr, kKey, kIV));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), expected.data(), &len1,
                                plaintext.data(), 32));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), expected.data() + len1, &len2,
                                plaintext.data() + 32, 32));
  ASSERT_TRUE(
      EVP_EncryptFinal_ex(ctx.get(), expected.data() + len1 + len2, &len3));
  ASSERT_EQ(expected.size(), static_cast<size_t>(len1 + len2 + len3));

  ASSERT_TRUE(
      EVP_EncryptInit_ex(ctx.get(), EVP_aes_128_cbc(), nullptr, kKey, kIV));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), in_place.data(), &len1,
                                in_place.data(), 32));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), in_place.data() + 32, &len2,
                                in_place.data() + 32, 32));
  ASSERT_TRUE(EVP_EncryptFinal_ex(ctx.get(), in_place.data() + 64, &len3));
  EXPECT_EQ(Bytes(expected), Bytes(in_place));

  // Decrypt, with padding, in one call.
  std::vector<uint8_t> decrypted = expected;
  ASSERT_TRUE(
      EVP_DecryptInit_ex(ctx.get(), EVP_aes_128_cbc(), nullptr, kKey, kIV));
  ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), decrypted.data(), &len1,
                                decrypted.data(),
                                static_cast<int>(decrypted.size())));
  ASSERT_TRUE(EVP_DecryptFinal_ex(ctx.get(), decrypted.data() + len1, &len2));
  decrypted.resize(static_cast<size_t>(len1 + len2));
  EXPECT_EQ(Bytes(plaintext), Bytes(decrypted));
}

static bool ChaCha20Poly1305IvValidate(size_t iv_size) {
  return iv_size == 12;
}

static bool ChaCha20Poly1305TagValidate(size_t tag_size) {
  return tag_size <= 16;
}

TEST(CipherTest, WycheproofChaCha20Poly1305) {
  std::string test_vectors =
          "third_party/wycheproof_testvectors/chacha20_poly1305_test.txt";
  FileTestGTest(test_vectors.c_str(), [&](FileTest *t) {
    t->IgnoreInstruction("type");
    t->IgnoreInstruction("tagSize");
    t->IgnoreInstruction("keySize");
    t->IgnoreInstruction("ivSize");

    std::vector<uint8_t> key, iv, msg, ct, aad, tag;
    ASSERT_TRUE(t->GetBytes(&key, "key"));
    ASSERT_TRUE(t->GetBytes(&iv, "iv"));
    ASSERT_TRUE(t->GetBytes(&msg, "msg"));
    ASSERT_TRUE(t->GetBytes(&ct, "ct"));
    ASSERT_TRUE(t->GetBytes(&aad, "aad"));
    ASSERT_TRUE(t->GetBytes(&tag, "tag"));

    WycheproofResult result;
    ASSERT_TRUE(GetWycheproofResult(t, &result));
    const EVP_CIPHER *cipher = EVP_chacha20_poly1305();
    ASSERT_TRUE(cipher);
    WycheproofFileTest(t, key, iv, msg, ct, aad, tag, result, cipher,
                       &ChaCha20Poly1305IvValidate,
                       &ChaCha20Poly1305TagValidate);
  });
}

#if defined(OPENSSL_64_BIT)
TEST(CipherTest, ChaCha20Poly1305RejectsCounterWrap) {
  static const uint8_t kKey[32] = {0};
  static const uint8_t kIV[12] = {0};
  static const size_t kInputLimit = (UINT64_C(1) << 32) * 64 - 64;
  uint8_t input = 0;
  uint8_t output = 0;

  bssl::ScopedEVP_CIPHER_CTX ctx;
  ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), EVP_chacha20_poly1305(),
                                 /*impl=*/nullptr, kKey, kIV));
  ASSERT_EQ(1, EVP_Cipher(ctx.get(), &output, &input, 1));

  // This reaches the counter limit and must fail before accessing the buffers.
  EXPECT_EQ(-1,
            EVP_Cipher(ctx.get(), &output, &input, kInputLimit - 1));
  EXPECT_EQ(CIPHER_R_TOO_LARGE, ERR_GET_REASON(ERR_get_error()));
}
#endif

static bool AesCcmIvValidate(size_t iv_size) {
  size_t L = 15 - iv_size;
  if (L < 2 || L > 8) {
    return false;
  }
  return true;
}

static bool AesCcmTagValidate(size_t tag_size) {
  if ((tag_size & 1) || tag_size < 4 || tag_size > 16) {
    return false;
  }
  return true;
}

TEST(CipherTest, WycheproofAesCcm) {
  std::string test_vectors =
          "third_party/wycheproof_testvectors/aes_ccm_test.txt";
  FileTestGTest(test_vectors.c_str(), [&](FileTest *t) {
    t->IgnoreInstruction("type");
    t->IgnoreInstruction("tagSize");
    t->IgnoreInstruction("ivSize");

    std::vector<uint8_t> key, iv, msg, ct, aad, tag;
    ASSERT_TRUE(t->GetBytes(&key, "key"));
    ASSERT_TRUE(t->GetBytes(&iv, "iv"));
    ASSERT_TRUE(t->GetBytes(&msg, "msg"));
    ASSERT_TRUE(t->GetBytes(&ct, "ct"));
    ASSERT_TRUE(t->GetBytes(&aad, "aad"));
    ASSERT_TRUE(t->GetBytes(&tag, "tag"));

    WycheproofResult result;
    ASSERT_TRUE(GetWycheproofResult(t, &result));

    std::string key_size;
    ASSERT_TRUE(t->GetInstruction(&key_size, "keySize"));
    uint32_t key_bits = std::stoi(key_size);
    const EVP_CIPHER *cipher;
    switch (key_bits) {
      case 128:
        cipher = EVP_aes_128_ccm();
        break;
      case 192:
        cipher = EVP_aes_192_ccm();
        break;
      case 256:
        cipher = EVP_aes_256_ccm();
        break;
      default:
        FAIL();
    }
    ASSERT_TRUE(cipher);
    WycheproofFileTest(t, key, iv, msg, ct, aad, tag, result, cipher,
                       &AesCcmIvValidate, &AesCcmTagValidate);
  });
}

TEST(CipherTest, WycheproofAESCBC) {
  FileTestGTest("third_party/wycheproof_testvectors/aes_cbc_pkcs5_test.txt",
                [](FileTest *t) {
                  t->IgnoreInstruction("type");
                  t->IgnoreInstruction("ivSize");

                  std::string key_size;
                  ASSERT_TRUE(t->GetInstruction(&key_size, "keySize"));
                  const EVP_CIPHER *cipher;
                  switch (atoi(key_size.c_str())) {
                    case 128:
                      cipher = EVP_aes_128_cbc();
                      break;
                    case 192:
                      cipher = EVP_aes_192_cbc();
                      break;
                    case 256:
                      cipher = EVP_aes_256_cbc();
                      break;
                    default:
                      FAIL() << "Unsupported key size: " << key_size;
                  }

                  std::vector<uint8_t> key, iv, msg, ct;
                  ASSERT_TRUE(t->GetBytes(&key, "key"));
                  ASSERT_TRUE(t->GetBytes(&iv, "iv"));
                  ASSERT_TRUE(t->GetBytes(&msg, "msg"));
                  ASSERT_TRUE(t->GetBytes(&ct, "ct"));
                  WycheproofResult result;
                  ASSERT_TRUE(GetWycheproofResult(t, &result));
                  TestCipher(cipher,
                             result.IsValid() ? Operation::kBoth
                                              : Operation::kInvalidDecrypt,
                             /*padding=*/true, key, iv, msg, ct, /*aad=*/{},
                             /*tag=*/{});
                });
}

TEST(CipherTest, SHA1WithSecretSuffix) {
  uint8_t buf[SHA_CBLOCK * 4];
  RAND_bytes(buf, sizeof(buf));
  // Hashing should run in time independent of the bytes.
  CONSTTIME_SECRET(buf, sizeof(buf));

  // Exhaustively testing interesting cases in this function is cubic in the
  // block size, so we test in 3-byte increments.
  constexpr size_t kSkip = 3;
  // This value should be less than 8 to test the edge case when the 8-byte
  // length wraps to the next block.
  static_assert(kSkip < 8, "kSkip is too large");

  // |EVP_final_with_secret_suffix_sha1| is sensitive to the public length of
  // the partial block previously hashed. In TLS, this is the HMAC prefix, the
  // header, and the public minimum padding length.
  for (size_t prefix = 0; prefix < SHA_CBLOCK; prefix += kSkip) {
    SCOPED_TRACE(prefix);
    // The first block is treated differently, so we run with up to three
    // blocks of length variability.
    for (size_t max_len = 0; max_len < 3 * SHA_CBLOCK; max_len += kSkip) {
      SCOPED_TRACE(max_len);
      for (size_t len = 0; len <= max_len; len += kSkip) {
        SCOPED_TRACE(len);

        uint8_t expected[SHA_DIGEST_LENGTH];
        SHA1(buf, prefix + len, expected);
        CONSTTIME_DECLASSIFY(expected, sizeof(expected));

        // Make a copy of the secret length to avoid interfering with the loop.
        size_t secret_len = len;
        CONSTTIME_SECRET(&secret_len, sizeof(secret_len));

        SHA_CTX ctx;
        SHA1_Init(&ctx);
        SHA1_Update(&ctx, buf, prefix);
        uint8_t computed[SHA_DIGEST_LENGTH];
        ASSERT_TRUE(EVP_final_with_secret_suffix_sha1(
            &ctx, computed, buf + prefix, secret_len, max_len));

        CONSTTIME_DECLASSIFY(computed, sizeof(computed));
        EXPECT_EQ(Bytes(expected), Bytes(computed));
      }
    }
  }
}

TEST(CipherTest, SHA256WithSecretSuffix) {
  uint8_t buf[SHA256_CBLOCK * 4];
  RAND_bytes(buf, sizeof(buf));
  // Hashing should run in time independent of the bytes.
  CONSTTIME_SECRET(buf, sizeof(buf));

  // Exhaustively testing interesting cases in this function is cubic in the
  // block size, so we test in 3-byte increments.
  constexpr size_t kSkip = 3;
  // This value should be less than 8 to test the edge case when the 8-byte
  // length wraps to the next block.
  static_assert(kSkip < 8, "kSkip is too large");

  // |EVP_final_with_secret_suffix_sha256| is sensitive to the public length of
  // the partial block previously hashed. In TLS, this is the HMAC prefix, the
  // header, and the public minimum padding length.
  for (size_t prefix = 0; prefix < SHA256_CBLOCK; prefix += kSkip) {
    SCOPED_TRACE(prefix);
    // The first block is treated differently, so we run with up to three
    // blocks of length variability.
    for (size_t max_len = 0; max_len < 3 * SHA256_CBLOCK; max_len += kSkip) {
      SCOPED_TRACE(max_len);
      for (size_t len = 0; len <= max_len; len += kSkip) {
        SCOPED_TRACE(len);

        uint8_t expected[SHA256_DIGEST_LENGTH];
        SHA256(buf, prefix + len, expected);
        CONSTTIME_DECLASSIFY(expected, sizeof(expected));

        // Make a copy of the secret length to avoid interfering with the loop.
        size_t secret_len = len;
        CONSTTIME_SECRET(&secret_len, sizeof(secret_len));

        SHA256_CTX ctx;
        SHA256_Init(&ctx);
        SHA256_Update(&ctx, buf, prefix);
        uint8_t computed[SHA256_DIGEST_LENGTH];
        ASSERT_TRUE(EVP_final_with_secret_suffix_sha256(
            &ctx, computed, buf + prefix, secret_len, max_len));

        CONSTTIME_DECLASSIFY(computed, sizeof(computed));
        EXPECT_EQ(Bytes(expected), Bytes(computed));
      }
    }
  }
}

TEST(CipherTest, SHA384WithSecretSuffix) {
  uint8_t buf[SHA384_CBLOCK * 4];
  RAND_bytes(buf, sizeof(buf));
  // Hashing should run in time independent of the bytes.
  CONSTTIME_SECRET(buf, sizeof(buf));

  // Exhaustively testing interesting cases in this function is cubic in the
  // block size, so we test in 7-byte increments.
  constexpr size_t kSkip = 7;
  // This value should be less than 16 to test the edge case when the 16-byte
  // length wraps to the next block.
  static_assert(kSkip < 16, "kSkip is too large");

  // |EVP_final_with_secret_suffix_sha384| is sensitive to the public length of
  // the partial block previously hashed. In TLS, this is the HMAC prefix, the
  // header, and the public minimum padding length.
  for (size_t prefix = 0; prefix < SHA384_CBLOCK; prefix += kSkip) {
    SCOPED_TRACE(prefix);
    // The first block is treated differently, so we run with up to three
    // blocks of length variability.
    for (size_t max_len = 0; max_len < 3 * SHA384_CBLOCK; max_len += kSkip) {
      SCOPED_TRACE(max_len);
      for (size_t len = 0; len <= max_len; len += kSkip) {
        SCOPED_TRACE(len);

        uint8_t expected[SHA384_DIGEST_LENGTH];
        SHA384(buf, prefix + len, expected);
        CONSTTIME_DECLASSIFY(expected, sizeof(expected));

        // Make a copy of the secret length to avoid interfering with the loop.
        size_t secret_len = len;
        CONSTTIME_SECRET(&secret_len, sizeof(secret_len));

        SHA512_CTX ctx;
        SHA384_Init(&ctx);
        SHA384_Update(&ctx, buf, prefix);
        uint8_t computed[SHA384_DIGEST_LENGTH];
        ASSERT_TRUE(EVP_final_with_secret_suffix_sha384(
            &ctx, computed, buf + prefix, secret_len, max_len));

        CONSTTIME_DECLASSIFY(computed, sizeof(computed));
        EXPECT_EQ(Bytes(expected), Bytes(computed));
      }
    }
  }
}


TEST(CipherTest, GetCipher) {
  const auto test_get_cipher = [](int nid, const char *name) {
    EXPECT_EQ(nid, EVP_CIPHER_nid(EVP_get_cipherbynid(nid)));
    EXPECT_EQ(nid, EVP_CIPHER_nid(EVP_get_cipherbyname(name)));
  };

  // canonical names
  test_get_cipher(NID_aes_128_cbc, "aes-128-cbc");
  test_get_cipher(NID_aes_128_cfb128, "aes-128-cfb");
  test_get_cipher(NID_aes_128_ctr, "aes-128-ctr");
  test_get_cipher(NID_aes_128_ecb, "aes-128-ecb");
  test_get_cipher(NID_aes_128_gcm, "aes-128-gcm");
  test_get_cipher(NID_aes_128_ofb128, "aes-128-ofb");
  test_get_cipher(NID_aes_192_cbc, "aes-192-cbc");
  test_get_cipher(NID_aes_192_cfb128, "aes-192-cfb");
  test_get_cipher(NID_aes_192_ctr, "aes-192-ctr");
  test_get_cipher(NID_aes_192_ecb, "aes-192-ecb");
  test_get_cipher(NID_aes_192_gcm, "aes-192-gcm");
  test_get_cipher(NID_aes_192_ofb128, "aes-192-ofb");
  test_get_cipher(NID_aes_256_cbc, "aes-256-cbc");
  test_get_cipher(NID_aes_256_cfb128, "aes-256-cfb");
  test_get_cipher(NID_aes_256_ctr, "aes-256-ctr");
  test_get_cipher(NID_aes_256_ecb, "aes-256-ecb");
  test_get_cipher(NID_aes_256_gcm, "aes-256-gcm");
  test_get_cipher(NID_aes_256_ofb128, "aes-256-ofb");
  test_get_cipher(NID_aes_256_xts, "aes-256-xts");
  test_get_cipher(NID_chacha20, "chacha20");
  test_get_cipher(NID_chacha20_poly1305, "chacha20-poly1305");
  test_get_cipher(NID_des_cbc, "des-cbc");
  test_get_cipher(NID_des_ecb, "des-ecb");
  test_get_cipher(NID_des_ede_cbc, "des-ede-cbc");
  test_get_cipher(NID_des_ede_ecb, "des-ede");
  test_get_cipher(NID_des_ede3_cbc, "des-ede3-cbc");
  test_get_cipher(NID_rc2_cbc, "rc2-cbc");
  test_get_cipher(NID_rc4, "rc4");
  test_get_cipher(NID_bf_cbc, "bf-cbc");
  test_get_cipher(NID_bf_cfb64, "bf-cfb");
  test_get_cipher(NID_bf_ecb, "bf-ecb");

  // aliases
  test_get_cipher(NID_des_ede3_cbc, "des-ede3-cbc");
  test_get_cipher(NID_des_cbc, "DES");
  test_get_cipher(NID_aes_256_cbc, "aes256");
  test_get_cipher(NID_aes_128_cbc, "aes128");
  test_get_cipher(NID_aes_128_gcm, "id-aes128-gcm");
  test_get_cipher(NID_aes_192_gcm, "id-aes192-gcm");
  test_get_cipher(NID_aes_256_gcm, "id-aes256-gcm");

  // error case
  EXPECT_FALSE(EVP_get_cipherbyname(nullptr));
  EXPECT_FALSE(EVP_get_cipherbyname("vigenère"));
  EXPECT_FALSE(EVP_get_cipherbynid(-1));
  EXPECT_FALSE(EVP_CIPHER_block_size(nullptr));
  EXPECT_FALSE(EVP_CIPHER_key_length(nullptr));
  EXPECT_FALSE(EVP_CIPHER_iv_length(nullptr));
}

// EVP_chacha20 is a raw ChaCha20 stream cipher wrapping |CRYPTO_chacha_20|.
// aioquic uses it by name for QUIC header protection. These tests validate the
// EVP wrapper against the already-tested primitive.
TEST(CipherTest, ChaCha20) {
  const EVP_CIPHER *cipher = EVP_get_cipherbyname("chacha20");
  ASSERT_TRUE(cipher);
  EXPECT_EQ(NID_chacha20, EVP_CIPHER_nid(cipher));
  EXPECT_EQ(1u, EVP_CIPHER_block_size(cipher));
  EXPECT_EQ(32u, EVP_CIPHER_key_length(cipher));
  EXPECT_EQ(16u, EVP_CIPHER_iv_length(cipher));

  uint8_t key[32], iv[16];
  RAND_bytes(key, sizeof(key));
  RAND_bytes(iv, sizeof(iv));
  // The EVP IV is a 64-bit little-endian counter followed by a 64-bit nonce.
  const uint32_t counter = CRYPTO_load_u32_le(iv);
  const uint8_t *nonce = iv + 4;

  // Compare the EVP path (whole and chunked) against the one-shot primitive for
  // a range of lengths, including sub-block and cross-block split points.
  for (size_t len : {size_t{0}, size_t{1}, size_t{5}, size_t{63}, size_t{64},
                     size_t{65}, size_t{127}, size_t{200}}) {
    std::vector<uint8_t> in(len), expected(len);
    RAND_bytes(in.data(), len);
    CRYPTO_chacha_20(expected.data(), in.data(), len, key, nonce, counter);

    // Whole input in one EVP_EncryptUpdate.
    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(
        EVP_EncryptInit_ex(ctx.get(), cipher, nullptr, key, iv));
    std::vector<uint8_t> out(len);
    int out_len = 0;
    ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), out.data(), &out_len, in.data(),
                                  (int)len));
    EXPECT_EQ((int)len, out_len);
    EXPECT_EQ(Bytes(expected), Bytes(out.data(), (size_t)out_len));

    // Same input fed one byte at a time to exercise keystream buffering.
    bssl::ScopedEVP_CIPHER_CTX ctx2;
    ASSERT_TRUE(
        EVP_EncryptInit_ex(ctx2.get(), cipher, nullptr, key, iv));
    std::vector<uint8_t> out2(len);
    for (size_t i = 0; i < len; i++) {
      int n = 0;
      ASSERT_TRUE(
          EVP_EncryptUpdate(ctx2.get(), out2.data() + i, &n, in.data() + i, 1));
      EXPECT_EQ(1, n);
    }
    EXPECT_EQ(Bytes(expected), Bytes(out2));
  }

  // aioquic's header-protection pattern: init with the key, then re-init the IV
  // per sample and encrypt five zero bytes. The counter/nonce must reset on the
  // IV-only re-init.
  bssl::ScopedEVP_CIPHER_CTX hp;
  ASSERT_TRUE(EVP_CipherInit_ex(hp.get(), cipher, nullptr, key, nullptr, 1));
  for (int trial = 0; trial < 3; trial++) {
    uint8_t sample[16];
    RAND_bytes(sample, sizeof(sample));
    ASSERT_TRUE(
        EVP_CipherInit_ex(hp.get(), nullptr, nullptr, nullptr, sample, 1));
    uint8_t zero[5] = {0}, mask[5];
    int n = 0;
    ASSERT_TRUE(EVP_CipherUpdate(hp.get(), mask, &n, zero, sizeof(zero)));
    EXPECT_EQ((int)sizeof(zero), n);

    uint8_t expected[5] = {0};
    CRYPTO_chacha_20(expected, expected, sizeof(expected), key, sample + 4,
                     CRYPTO_load_u32_le(sample));
    EXPECT_EQ(Bytes(expected), Bytes(mask));
  }
}

TEST(CipherTest, ChaCha20CounterRollover) {
  const std::vector<uint8_t> key = HexToBytes(
      "000102030405060708090a0b0c0d0e0f"
      "101112131415161718191a1b1c1d1e1f");
  const std::vector<uint8_t> iv =
      HexToBytes("feffffff0403020108090a0b0c0d0e0f");
  const std::vector<uint8_t> openssl_expected = HexToBytes(
      "7feaa58a0d06292287d24ea10e9318c0ab1a897fe5169a5676b0cd6b3cfcb159"
      "b059ea1be698ce889905f654393212cb1b01a1046e4d5caa1419c234df9814d7"
      "ecd140157cf30b04b26e855abe1bf204c59ecfc959ec6db589f69f0bea9647bd"
      "1928f3835340478e7f7c18d694505d77ee8c9bcee4c1e0e69b771c472ef71c5"
      "f3ea4fa8a0d1fe8df9ba96084fc53bae4633537a7f1e67edf9297ed1a096cf83"
      "ba2a9731ec2e83b4bce9c2d91d28810492fa14123b3e88a7a472079fb0bc9da"
      "9240661c9485c9f4bba5d3ee17b2fad026dcfe625085a86028188e8d59395dfd"
      "db2b43eafc7648666c77f077a61f98318aba9ea00c02e83b55a5a6bc34f0ce3"
      "df9");
  ASSERT_EQ(256u, openssl_expected.size());
  std::vector<uint8_t> input(openssl_expected.size());
  for (size_t i = 0; i < input.size(); i++) {
    input[i] = (uint8_t)i;
  }

  for (size_t chunk_size : {input.size(), size_t{1}, size_t{65}}) {
    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), EVP_chacha20(), nullptr,
                                   key.data(), iv.data()));
    std::vector<uint8_t> out(input.size());
    size_t offset = 0;
    while (offset < input.size()) {
      const size_t todo = std::min(chunk_size, input.size() - offset);
      int out_len = 0;
      ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), out.data() + offset, &out_len,
                                    input.data() + offset, (int)todo));
      ASSERT_EQ(todo, (size_t)out_len);
      offset += todo;
    }
    EXPECT_EQ(Bytes(openssl_expected), Bytes(out));
  }
}

// Re-initialization must discard buffered keystream, matching OpenSSL.
TEST(CipherTest, ChaCha20Reinit) {
  const EVP_CIPHER *cipher = EVP_chacha20();
  uint8_t key1[32], key2[32], iv[16];
  RAND_bytes(key1, sizeof(key1));
  RAND_bytes(key2, sizeof(key2));
  RAND_bytes(iv, sizeof(iv));
  iv[3] = 0;  // Keep the counter away from 32-bit wraparound.
  const uint32_t counter = CRYPTO_load_u32_le(iv);
  const uint8_t *nonce = iv + 4;

  auto keystream = [](const uint8_t *k, const uint8_t *n, uint32_t ctr) {
    std::vector<uint8_t> ks(5, 0);
    CRYPTO_chacha_20(ks.data(), ks.data(), ks.size(), k, n, ctr);
    return ks;
  };
  const uint8_t zero[64] = {0};
  uint8_t out[64];
  int n = 0;

  // Re-key mid-block without an IV: the current block is regenerated under
  // the new key.
  bssl::ScopedEVP_CIPHER_CTX ctx;
  ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), cipher, nullptr, key1, iv));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), out, &n, zero, 5));
  ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), nullptr, nullptr, key2, nullptr));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), out, &n, zero, 5));
  EXPECT_EQ(Bytes(keystream(key2, nonce, counter)), Bytes(out, 5));

  // Exhaust the buffered block exactly, then re-init: the next output starts
  // at the following block rather than reusing the consumed one.
  bssl::ScopedEVP_CIPHER_CTX ctx2;
  ASSERT_TRUE(EVP_EncryptInit_ex(ctx2.get(), cipher, nullptr, key1, iv));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx2.get(), out, &n, zero, 5));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx2.get(), out, &n, zero, 59));
  ASSERT_TRUE(
      EVP_EncryptInit_ex(ctx2.get(), nullptr, nullptr, nullptr, nullptr));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx2.get(), out, &n, zero, 5));
  EXPECT_EQ(Bytes(keystream(key1, nonce, counter + 1)), Bytes(out, 5));

  // A key-only init on a fresh context starts from an all-zero IV.
  const uint8_t zero_nonce[12] = {0};
  bssl::ScopedEVP_CIPHER_CTX ctx3;
  ASSERT_TRUE(EVP_EncryptInit_ex(ctx3.get(), cipher, nullptr, key1, nullptr));
  ASSERT_TRUE(EVP_EncryptUpdate(ctx3.get(), out, &n, zero, 5));
  EXPECT_EQ(Bytes(keystream(key1, zero_nonce, 0)), Bytes(out, 5));
}

OPENSSL_BEGIN_ALLOW_DEPRECATED
// |EVP_add_cipher| is a no-op that exists for OpenSSL compatibility. Callers
// such as aioquic register ciphers with it at startup and then look them up.
TEST(CipherTest, AddCipher) {
  const EVP_CIPHER *ciphers[] = {EVP_aes_128_ecb(), EVP_aes_128_gcm(),
                                 EVP_aes_256_ecb(), EVP_aes_256_gcm()};
  for (const EVP_CIPHER *cipher : ciphers) {
    EXPECT_EQ(1, EVP_add_cipher(cipher));
    EXPECT_EQ(cipher, EVP_get_cipherbynid(EVP_CIPHER_nid(cipher)));
    EXPECT_EQ(cipher,
              EVP_get_cipherbyname(OBJ_nid2sn(EVP_CIPHER_nid(cipher))));
  }
  EXPECT_EQ(0, EVP_add_cipher(nullptr));
}
OPENSSL_END_ALLOW_DEPRECATED

TEST(CipherTest, GCMZeroLengthUpdateIsNoOp) {
  static const uint8_t kKey[16] = {0};
  static const uint8_t kIV[12] = {0};
  static const uint8_t kAAD[10] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
  static const uint8_t kPlaintext[16] = {0, 1, 2, 3, 4, 5, 6, 7,
                                         8, 9, 10, 11, 12, 13, 14, 15};
  static constexpr size_t kFirstAADLen = 5;

  uint8_t ciphertext[sizeof(kPlaintext)];
  uint8_t tag[16];
  {
    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), EVP_aes_128_gcm(), nullptr, kKey,
                                   kIV));
    int out_len;
    ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), nullptr, &out_len, kAAD,
                                  sizeof(kAAD)));
    ASSERT_EQ(out_len, static_cast<int>(sizeof(kAAD)));
    ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), ciphertext, &out_len, kPlaintext,
                                  sizeof(kPlaintext)));
    ASSERT_EQ(out_len, static_cast<int>(sizeof(kPlaintext)));
    int final_len;
    ASSERT_TRUE(EVP_EncryptFinal_ex(ctx.get(), ciphertext + out_len,
                                    &final_len));
    ASSERT_EQ(final_len, 0);
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_GET_TAG,
                                    sizeof(tag), tag));
  }

  auto update = [](EVP_CIPHER_CTX *ctx, bool encrypt, bool use_evp_cipher,
                   uint8_t *out, int *out_len, const uint8_t *in, int in_len) {
    if (use_evp_cipher) {
      return EVP_CipherUpdate(ctx, out, out_len, in, in_len);
    }
    return encrypt ? EVP_EncryptUpdate(ctx, out, out_len, in, in_len)
                   : EVP_DecryptUpdate(ctx, out, out_len, in, in_len);
  };

  for (bool use_evp_cipher : {false, true}) {
    SCOPED_TRACE(use_evp_cipher);
    for (bool encrypt : {false, true}) {
      SCOPED_TRACE(encrypt);
      bssl::ScopedEVP_CIPHER_CTX ctx;
      ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), EVP_aes_128_gcm(), nullptr,
                                    kKey, kIV, encrypt));

      int out_len;
      ASSERT_TRUE(update(ctx.get(), encrypt, use_evp_cipher, nullptr, &out_len,
                         kAAD, kFirstAADLen));
      ASSERT_EQ(out_len, static_cast<int>(kFirstAADLen));
      out_len = -1;
      ASSERT_TRUE(update(ctx.get(), encrypt, use_evp_cipher, nullptr, &out_len,
                         nullptr, 0));
      ASSERT_EQ(out_len, 0);
      ASSERT_TRUE(update(ctx.get(), encrypt, use_evp_cipher, nullptr, &out_len,
                         kAAD + kFirstAADLen,
                         sizeof(kAAD) - kFirstAADLen));
      ASSERT_EQ(out_len,
                static_cast<int>(sizeof(kAAD) - kFirstAADLen));

      const uint8_t *input = encrypt ? kPlaintext : ciphertext;
      uint8_t output[sizeof(kPlaintext)];
      ASSERT_TRUE(update(ctx.get(), encrypt, use_evp_cipher, output, &out_len,
                         input, sizeof(kPlaintext)));
      ASSERT_EQ(out_len, static_cast<int>(sizeof(kPlaintext)));

      if (!encrypt) {
        ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_SET_TAG,
                                        sizeof(tag), tag));
      }
      int final_len;
      ASSERT_TRUE(
          EVP_CipherFinal_ex(ctx.get(), output + out_len, &final_len));
      ASSERT_EQ(final_len, 0);

      if (encrypt) {
        uint8_t output_tag[sizeof(tag)];
        ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_GET_TAG,
                                        sizeof(output_tag), output_tag));
        EXPECT_EQ(Bytes(output), Bytes(ciphertext));
        EXPECT_EQ(Bytes(output_tag), Bytes(tag));
      } else {
        EXPECT_EQ(Bytes(output), Bytes(kPlaintext));
      }
    }
  }
}

// Test the AES-GCM EVP_CIPHER's internal IV management APIs. OpenSSH uses these
// APIs.
TEST(CipherTest, GCMIncrementingIV) {
  const EVP_CIPHER *kCipher = EVP_aes_128_gcm();
  static const uint8_t kKey[16] = {0, 1, 2,  3,  4,  5,  6,  7,
                                   8, 9, 10, 11, 12, 13, 14, 15};
  static const uint8_t kInput[] = {'h', 'e', 'l', 'l', 'o'};

  auto expect_iv = [&](EVP_CIPHER_CTX *ctx, bssl::Span<const uint8_t> iv,
                       bool enc) {
    // Make a reference ciphertext.
    bssl::ScopedEVP_CIPHER_CTX ref;
    ASSERT_TRUE(EVP_EncryptInit_ex(ref.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ref.get(), EVP_CTRL_AEAD_SET_IVLEN,
                                    static_cast<int>(iv.size()), nullptr));
    ASSERT_TRUE(EVP_EncryptInit_ex(ref.get(), /*cipher=*/nullptr,
                                   /*impl=*/nullptr, /*key=*/nullptr,
                                   iv.data()));
    uint8_t ciphertext[sizeof(kInput)];
    int ciphertext_len;
    ASSERT_TRUE(EVP_EncryptUpdate(ref.get(), ciphertext, &ciphertext_len,
                                  kInput, sizeof(kInput)));
    int extra_len;
    ASSERT_TRUE(EVP_EncryptFinal_ex(ref.get(), nullptr, &extra_len));
    ASSERT_EQ(extra_len, 0);
    uint8_t tag[16];
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ref.get(), EVP_CTRL_AEAD_GET_TAG,
                                    sizeof(tag), tag));

    if (enc) {
      uint8_t actual[sizeof(kInput)];
      int actual_len;
      ASSERT_TRUE(
          EVP_EncryptUpdate(ctx, actual, &actual_len, kInput, sizeof(kInput)));
      ASSERT_TRUE(EVP_EncryptFinal_ex(ctx, nullptr, &extra_len));
      ASSERT_EQ(extra_len, 0);
      EXPECT_EQ(Bytes(actual, actual_len), Bytes(ciphertext, ciphertext_len));
      uint8_t actual_tag[16];
      ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG,
                                      sizeof(actual_tag), actual_tag));
      EXPECT_EQ(Bytes(actual_tag), Bytes(tag));
    } else {
      ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_TAG, sizeof(tag),
                                      const_cast<uint8_t *>(tag)));
      uint8_t actual[sizeof(kInput)];
      int actual_len;
      ASSERT_TRUE(EVP_DecryptUpdate(ctx, actual, &actual_len, ciphertext,
                                    sizeof(ciphertext)));
      ASSERT_TRUE(EVP_DecryptFinal_ex(ctx, nullptr, &extra_len));
      ASSERT_EQ(extra_len, 0);
      EXPECT_EQ(Bytes(actual, actual_len), Bytes(kInput));
    }
  };

  {
    // Passing in a fixed IV length of -1 sets the whole IV, but then configures
    // |EVP_CIPHER_CTX| to increment the bottom 8 bytes of the IV.
    static const uint8_t kIV1[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};
    static const uint8_t kIV2[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13};
    static const uint8_t kIV3[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14};
    static const uint8_t kIV4[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15};

    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, -1,
                                    const_cast<uint8_t *>(kIV1)));

    // EVP_CTRL_GCM_IV_GEN both configures and returns the IV.
    uint8_t iv[12];
    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV1));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV1, /*enc=*/true));

    // Continuing to run EVP_CTRL_GCM_IV_GEN should increment the IV.
    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV2));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV2, /*enc=*/true));

    // Passing in a shorter length outputs the suffix portion.
    uint8_t suffix[8];
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN,
                                    sizeof(suffix), suffix));
    EXPECT_EQ(Bytes(suffix),
              Bytes(bssl::MakeConstSpan(kIV3).last(sizeof(suffix))));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV3, /*enc=*/true));

    // A length of -1 returns the whole IV.
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, -1, iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV4));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV4, /*enc=*/true));
  }

  {
    // Similar to the above, but for decrypting.
    static const uint8_t kIV1[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};
    static const uint8_t kIV2[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13};

    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, -1,
                                    const_cast<uint8_t *>(kIV1)));

    uint8_t iv[12];
    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV1));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV1, /*enc=*/false));

    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV2));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV2, /*enc=*/false));
  }

  {
    // Test that only the bottom 8 bytes are used as a counter.
    static const uint8_t kIV1[12] = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                                     0xff, 0xff, 0xff, 0xff, 0xff, 0xff};
    static const uint8_t kIV2[12] = {0xff, 0xff, 0xff, 0xff, 0x00, 0x00,
                                     0x00, 0x00, 0x00, 0x00, 0x00, 0x00};
    static const uint8_t kIV3[12] = {0xff, 0xff, 0xff, 0xff, 0x00, 0x00,
                                     0x00, 0x00, 0x00, 0x00, 0x00, 0x01};

    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, -1,
                                    const_cast<uint8_t *>(kIV1)));

    uint8_t iv[12];
    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV1));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV1, /*enc=*/true));

    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV2));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV2, /*enc=*/true));

    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV3));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV3, /*enc=*/true));
  }

  {
    // Test with a longer IV length.
    static const uint8_t kIV1[16] = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                                     0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                                     0xff, 0xff, 0xff, 0xff};
    static const uint8_t kIV2[16] = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                                     0xff, 0xff, 0x00, 0x00, 0x00, 0x00,
                                     0x00, 0x00, 0x00, 0x00};
    static const uint8_t kIV3[16] = {0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                                     0xff, 0xff, 0x00, 0x00, 0x00, 0x00,
                                     0x00, 0x00, 0x00, 0x01};

    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IVLEN,
                                    sizeof(kIV1), nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, -1,
                                    const_cast<uint8_t *>(kIV1)));

    uint8_t iv[16];
    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV1));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV1, /*enc=*/true));

    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV2));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV2, /*enc=*/true));

    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN, sizeof(iv), iv));
    EXPECT_EQ(Bytes(iv), Bytes(kIV3));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV3, /*enc=*/true));
  }

  {
    // When decrypting, callers are expected to configure the fixed half and
    // invocation half separately. The two will get stitched together into the
    // final IV.
    const uint8_t kIV[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};

    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 4,
                                    const_cast<uint8_t *>(kIV)));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_SET_IV_INV, 8,
                                    const_cast<uint8_t *>(kIV + 4)));
    // EVP_CTRL_GCM_SET_IV_INV is sufficient to configure the IV. There is no
    // need to call EVP_CTRL_GCM_IV_GEN.
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV, /*enc=*/false));
  }

  {
    // Stitching together a decryption IV that exceeds the standard IV length.
    const uint8_t kIV[16] = {1, 2,  3,  4,  5,  6,  7,  8,
                             9, 10, 11, 12, 13, 14, 15, 16};

    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IVLEN,
                                    sizeof(kIV), nullptr));

    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 4,
                                    const_cast<uint8_t *>(kIV)));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_SET_IV_INV, 12,
                                    const_cast<uint8_t *>(kIV + 4)));
    // EVP_CTRL_GCM_SET_IV_INV is sufficient to configure the IV. There is no
    // need to call EVP_CTRL_GCM_IV_GEN.
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), kIV, /*enc=*/false));
  }

  {
    // Fixed IVs must be at least 4 bytes and admit at least an 8 byte counter.
    const uint8_t kIV[16] = {1, 2,  3,  4,  5,  6,  7,  8,
                             9, 10, 11, 12, 13, 14, 15, 16};

    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));

    // This means the default IV length only allows a 4/8 split.
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 0,
                                     const_cast<uint8_t *>(kIV)));
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 3,
                                     const_cast<uint8_t *>(kIV)));
    EXPECT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 4,
                                    const_cast<uint8_t *>(kIV)));
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 5,
                                     const_cast<uint8_t *>(kIV)));
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 16,
                                     const_cast<uint8_t *>(kIV)));

    // A longer IV allows a wider range.
    ASSERT_TRUE(
        EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IVLEN, 16, nullptr));
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 0,
                                     const_cast<uint8_t *>(kIV)));
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 3,
                                     const_cast<uint8_t *>(kIV)));
    EXPECT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 4,
                                    const_cast<uint8_t *>(kIV)));
    EXPECT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 6,
                                    const_cast<uint8_t *>(kIV)));
    EXPECT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 8,
                                    const_cast<uint8_t *>(kIV)));
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 9,
                                     const_cast<uint8_t *>(kIV)));
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, 16,
                                     const_cast<uint8_t *>(kIV)));
  }

  {
    // When encrypting, setting a fixed IV randomizes the counter portion.
    const uint8_t kFixedIV[4] = {1, 2, 3, 4};
    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED,
                                    sizeof(kFixedIV),
                                    const_cast<uint8_t *>(kFixedIV)));
    uint8_t counter[8];
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN,
                                    sizeof(counter), counter));

    uint8_t iv[12];
    memcpy(iv, kFixedIV, sizeof(kFixedIV));
    memcpy(iv + sizeof(kFixedIV), counter, sizeof(counter));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), iv, /*enc=*/true));

    // The counter continues to act as a counter.
    uint8_t counter2[8];
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN,
                                    sizeof(counter2), counter2));
    EXPECT_EQ(CRYPTO_load_u64_be(counter2), CRYPTO_load_u64_be(counter) + 1);
    memcpy(iv + sizeof(kFixedIV), counter2, sizeof(counter2));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), iv, /*enc=*/true));
  }

  {
    // Same as above, but with a larger IV.
    const uint8_t kFixedIV[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IVLEN,
                                    sizeof(kFixedIV) + 8, nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED,
                                    sizeof(kFixedIV),
                                    const_cast<uint8_t *>(kFixedIV)));
    uint8_t counter[8];
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN,
                                    sizeof(counter), counter));

    uint8_t iv[16];
    memcpy(iv, kFixedIV, sizeof(kFixedIV));
    memcpy(iv + sizeof(kFixedIV), counter, sizeof(counter));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), iv, /*enc=*/true));

    // The counter continues to act as a counter.
    uint8_t counter2[8];
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN,
                                    sizeof(counter2), counter2));
    EXPECT_EQ(CRYPTO_load_u64_be(counter2), CRYPTO_load_u64_be(counter) + 1);
    memcpy(iv + sizeof(kFixedIV), counter2, sizeof(counter2));
    ASSERT_NO_FATAL_FAILURE(expect_iv(ctx.get(), iv, /*enc=*/true));
  }

  {
    // If GCM IV length is less than 8, SET_IV_FIXED(-1) is allowed to succeed,
    // but a subsequent EVP_CTRL_GCM_IV_GEN call must fail rather than
    // underflow the counter pointer.
    static const uint8_t kShortIV[7] = {1, 2, 3, 4, 5, 6, 7};
    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IVLEN,
                                    sizeof(kShortIV), nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED, -1,
                                    const_cast<uint8_t *>(kShortIV)));
    uint8_t counter[8];
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_IV_GEN,
                                     sizeof(counter), counter));
  }

  {
    // EVP_CTRL_GCM_SET_IV_INV should not overflow the IV.
    static const uint8_t kFixedIV[4] = {1, 2, 3, 4};
    static const uint8_t kIVInvTooLarge[13] = {1, 2, 3,  4,  5,  6, 7,
                                               8, 9, 10, 11, 12, 13};
    bssl::ScopedEVP_CIPHER_CTX ctx;
    ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                   /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IV_FIXED,
                                    sizeof(kFixedIV),
                                    const_cast<uint8_t *>(kFixedIV)));
    // Negative lengths are invalid.
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_SET_IV_INV, -1,
                                     const_cast<uint8_t *>(kIVInvTooLarge)));
    // Overflows the IV.
    EXPECT_FALSE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_SET_IV_INV,
                                     sizeof(kIVInvTooLarge),
                                     const_cast<uint8_t *>(kIVInvTooLarge)));
  }
}

// Regression for EVP_CTRL_AEAD_SET_IVLEN not maintaining the invariant
// alloc-size(gctx->iv) >= gctx->ivlen for the legacy AES-GCM EVP path.
// Zig-zagging ivlen across EVP_MAX_IV_LENGTH with EVP_CIPHER_CTX_copy
// interleaved used to leave gctx->iv pointing at an undersized buffer, so a
// subsequent EncryptInit_ex would OOB-write the IV and later GCM_IV_GEN
// could satisfy the ivlen >= 8 guard on a 4-byte allocation.
TEST(CipherTest, GCMRepeatedlyChangeIVLength) {
  const EVP_CIPHER *kCipher = EVP_aes_128_gcm();
  static const uint8_t kKey[16] = {0, 1, 2,  3,  4,  5,  6,  7,
                                   8, 9, 10, 11, 12, 13, 14, 15};
  static const uint8_t kInput[] = {'h', 'e', 'l', 'l', 'o'};

  const std::vector<std::vector<int>> kLengthSequences = {
      {64, 128, 256},
      {12, 13, 14, 15, 16},
      {256, 128, 64},
      {12, 11, 10, 9},
      {256, 128, 64, 32, 16, 8, 4, 8, 16},
      {256, 128, 64, 32, 16, 8, 4, 8, 16, 32, 64, 128},
  };

  for (size_t i = 0; i < kLengthSequences.size(); i++) {
    const std::vector<int> &seq = kLengthSequences[i];
    SCOPED_TRACE(i);
    const int final_len = seq.back();
    std::vector<uint8_t> iv(final_len, 0);

    // Compute the expected ciphertext + tag by setting the final IV length in
    // one step.
    uint8_t expected_ct[sizeof(kInput)];
    uint8_t expected_tag[16];
    {
      bssl::UniquePtr<EVP_CIPHER_CTX> ref(EVP_CIPHER_CTX_new());
      ASSERT_TRUE(ref);
      ASSERT_TRUE(EVP_EncryptInit_ex(ref.get(), kCipher, /*impl=*/nullptr, kKey,
                                     /*iv=*/nullptr));
      ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ref.get(), EVP_CTRL_AEAD_SET_IVLEN,
                                      final_len, nullptr));
      ASSERT_TRUE(EVP_EncryptInit_ex(ref.get(), /*cipher=*/nullptr,
                                     /*impl=*/nullptr, /*key=*/nullptr,
                                     iv.data()));
      int ct_len = 0, extra = 0;
      ASSERT_TRUE(EVP_EncryptUpdate(ref.get(), expected_ct, &ct_len, kInput,
                                    sizeof(kInput)));
      ASSERT_TRUE(EVP_EncryptFinal_ex(ref.get(), nullptr, &extra));
      ASSERT_EQ(extra, 0);
      ASSERT_EQ(ct_len, static_cast<int>(sizeof(kInput)));
      ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ref.get(), EVP_CTRL_AEAD_GET_TAG,
                                      sizeof(expected_tag), expected_tag));
    }

    for (bool copy : {false, true}) {
      SCOPED_TRACE(copy);
      bssl::UniquePtr<EVP_CIPHER_CTX> ctx(EVP_CIPHER_CTX_new());
      ASSERT_TRUE(ctx);
      ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), kCipher, /*impl=*/nullptr, kKey,
                                     /*iv=*/nullptr));
      ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));

      // Walk the sequence, interleaving copies. The last SET_IVLEN leaves
      // ivlen == final_len, matching the reference encrypt above.
      for (int len : seq) {
        ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_IVLEN, len,
                                        nullptr));
        ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
      }

      ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), /*cipher=*/nullptr,
                                     /*impl=*/nullptr, /*key=*/nullptr,
                                     iv.data()));
      ASSERT_TRUE(MaybeCopyCipherContext(copy, &ctx));
      uint8_t ct[sizeof(kInput)];
      int ct_len = 0, extra = 0;
      ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), ct, &ct_len, kInput,
                                    sizeof(kInput)));
      ASSERT_TRUE(EVP_EncryptFinal_ex(ctx.get(), nullptr, &extra));
      ASSERT_EQ(extra, 0);
      ASSERT_EQ(ct_len, static_cast<int>(sizeof(kInput)));
      uint8_t tag[16];
      ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_GET_TAG,
                                      sizeof(tag), tag));

      EXPECT_EQ(Bytes(ct, ct_len), Bytes(expected_ct, sizeof(expected_ct)));
      EXPECT_EQ(Bytes(tag), Bytes(expected_tag));
    }
  }
}
// The OpenSSL EVP_CTRL_CCM_* control names are aliases of the generic
// EVP_CTRL_AEAD_* controls, whose behavior is covered by the existing CCM
// tests.
static_assert(EVP_CTRL_CCM_SET_IVLEN == EVP_CTRL_AEAD_SET_IVLEN,
              "EVP_CTRL_CCM_SET_IVLEN must alias EVP_CTRL_AEAD_SET_IVLEN");
static_assert(EVP_CTRL_CCM_GET_TAG == EVP_CTRL_AEAD_GET_TAG,
              "EVP_CTRL_CCM_GET_TAG must alias EVP_CTRL_AEAD_GET_TAG");
static_assert(EVP_CTRL_CCM_SET_TAG == EVP_CTRL_AEAD_SET_TAG,
              "EVP_CTRL_CCM_SET_TAG must alias EVP_CTRL_AEAD_SET_TAG");

TEST(CipherTest, CCMRejectsRepeatedPayloadUpdate) {
  static const uint8_t kPlaintext[16] = {0};

  for (const EVP_CIPHER *cipher :
       {EVP_aes_128_ccm(), EVP_aes_192_ccm(), EVP_aes_256_ccm()}) {
    SCOPED_TRACE(EVP_CIPHER_key_length(cipher));
    std::vector<uint8_t> key(EVP_CIPHER_key_length(cipher));
    std::vector<uint8_t> iv(EVP_CIPHER_iv_length(cipher));

    bssl::ScopedEVP_CIPHER_CTX repeated_ctx;
    // Select and initialize the AES-CCM cipher.
    ASSERT_TRUE(EVP_EncryptInit_ex(repeated_ctx.get(), cipher,
                                   /*impl=*/nullptr, /*key=*/nullptr,
                                   /*iv=*/nullptr));
    // Configure a 16-byte authentication tag.
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(
        repeated_ctx.get(), EVP_CTRL_AEAD_SET_TAG, 16, nullptr));
    // Reuse the selected cipher and set its key and IV.
    ASSERT_TRUE(EVP_EncryptInit_ex(repeated_ctx.get(), /*cipher=*/nullptr,
                                   /*impl=*/nullptr, key.data(), iv.data()));

    int repeated_out_len = 0;
    // Declare the total plaintext length without processing data.
    ASSERT_TRUE(EVP_EncryptUpdate(
        repeated_ctx.get(), /*out=*/nullptr, &repeated_out_len,
        /*in=*/nullptr, sizeof(kPlaintext)));
    ASSERT_EQ(static_cast<int>(sizeof(kPlaintext)), repeated_out_len);

    uint8_t repeated_ciphertext[sizeof(kPlaintext)];
    // Encrypt the single permitted plaintext buffer.
    ASSERT_TRUE(EVP_EncryptUpdate(repeated_ctx.get(), repeated_ciphertext,
                                  &repeated_out_len, kPlaintext,
                                  sizeof(kPlaintext)));
    ASSERT_EQ(static_cast<int>(sizeof(kPlaintext)), repeated_out_len);

    // Reject a second plaintext encryption with the same CCM state.
    ERR_clear_error();
    EXPECT_FALSE(EVP_EncryptUpdate(repeated_ctx.get(), repeated_ciphertext,
                                   &repeated_out_len, kPlaintext,
                                   sizeof(kPlaintext)));
    EXPECT_EQ(ERR_GET_REASON(ERR_peek_last_error()),
              CIPHER_R_INVALID_OPERATION);
    ERR_clear_error();

    bssl::ScopedEVP_CIPHER_CTX valid_ctx;
    ASSERT_TRUE(EVP_EncryptInit_ex(valid_ctx.get(), cipher, /*impl=*/nullptr,
                                   /*key=*/nullptr, /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(valid_ctx.get(), EVP_CTRL_AEAD_SET_TAG, 16,
                                    nullptr));
    ASSERT_TRUE(EVP_EncryptInit_ex(valid_ctx.get(), /*cipher=*/nullptr,
                                   /*impl=*/nullptr, key.data(), iv.data()));

    int valid_out_len = 0;
    ASSERT_TRUE(EVP_EncryptUpdate(valid_ctx.get(), /*out=*/nullptr,
                                  &valid_out_len, /*in=*/nullptr,
                                  sizeof(kPlaintext)));
    ASSERT_EQ(static_cast<int>(sizeof(kPlaintext)), valid_out_len);

    uint8_t ciphertext[sizeof(kPlaintext)];
    ASSERT_TRUE(EVP_EncryptUpdate(valid_ctx.get(), ciphertext, &valid_out_len,
                                  kPlaintext, sizeof(kPlaintext)));
    ASSERT_EQ(static_cast<int>(sizeof(kPlaintext)), valid_out_len);

    uint8_t final_output = 0;
    int final_len = 0;
    ASSERT_TRUE(
        EVP_EncryptFinal_ex(valid_ctx.get(), &final_output, &final_len));
    ASSERT_EQ(0, final_len);

    uint8_t tag[16] = {0};
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(valid_ctx.get(), EVP_CTRL_AEAD_GET_TAG,
                                    sizeof(tag), tag));

    uint8_t invalid_tag[sizeof(tag)] = {0};
    OPENSSL_memcpy(invalid_tag, tag, sizeof(tag));
    invalid_tag[0] ^= 1;

    bssl::ScopedEVP_CIPHER_CTX decrypt_ctx;
    ASSERT_TRUE(EVP_DecryptInit_ex(decrypt_ctx.get(), cipher, /*impl=*/nullptr,
                                   /*key=*/nullptr, /*iv=*/nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(decrypt_ctx.get(), EVP_CTRL_AEAD_SET_TAG,
                                    sizeof(invalid_tag), invalid_tag));
    ASSERT_TRUE(EVP_DecryptInit_ex(decrypt_ctx.get(), /*cipher=*/nullptr,
                                   /*impl=*/nullptr, key.data(), iv.data()));

    int decrypted_len = 0;
    ASSERT_TRUE(EVP_DecryptUpdate(decrypt_ctx.get(), /*out=*/nullptr,
                                  &decrypted_len, /*in=*/nullptr,
                                  sizeof(ciphertext)));
    ASSERT_EQ(static_cast<int>(sizeof(ciphertext)), decrypted_len);

    uint8_t decrypted[sizeof(ciphertext)] = {0};
    ASSERT_FALSE(EVP_DecryptUpdate(decrypt_ctx.get(), decrypted, &decrypted_len,
                                   ciphertext, sizeof(ciphertext)));

    // Reject a retry after decryption consumed the message state, even when
    // authentication failed.
    ERR_clear_error();
    EXPECT_FALSE(EVP_DecryptUpdate(decrypt_ctx.get(), decrypted, &decrypted_len,
                                   ciphertext, sizeof(ciphertext)));
    EXPECT_EQ(ERR_GET_REASON(ERR_peek_last_error()),
              CIPHER_R_INVALID_OPERATION);
    ERR_clear_error();

    // A new IV starts a new message and clears the consumed state.
    ASSERT_TRUE(EVP_DecryptInit_ex(decrypt_ctx.get(), /*cipher=*/nullptr,
                                   /*impl=*/nullptr, /*key=*/nullptr,
                                   iv.data()));
    ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(decrypt_ctx.get(), EVP_CTRL_AEAD_SET_TAG,
                                    sizeof(tag), tag));
    ASSERT_TRUE(EVP_DecryptUpdate(decrypt_ctx.get(), /*out=*/nullptr,
                                  &decrypted_len, /*in=*/nullptr,
                                  sizeof(ciphertext)));
    ASSERT_TRUE(EVP_DecryptUpdate(decrypt_ctx.get(), decrypted, &decrypted_len,
                                  ciphertext, sizeof(ciphertext)));
    EXPECT_EQ(Bytes(decrypted), Bytes(kPlaintext));
  }
}

#define CHECK_ERROR(function, err) \
    ERR_clear_error();                 \
    EXPECT_FALSE(function);                          \
    EXPECT_EQ(err, ERR_GET_REASON(ERR_peek_last_error()));

TEST(CipherTest, Empty_EVP_CIPHER_CTX_V1187459157) {
  int in_len = 10;
  std::vector<uint8_t> in_vec(in_len);
  int out_len = in_len + 256;
  std::vector<uint8_t> out_vec(out_len);

  CHECK_ERROR(EVP_EncryptUpdate(nullptr, out_vec.data(), &out_len, in_vec.data(), in_len), ERR_R_PASSED_NULL_PARAMETER);

  bssl::UniquePtr<EVP_CIPHER_CTX> ctx(EVP_CIPHER_CTX_new());
  CHECK_ERROR(EVP_EncryptUpdate(ctx.get(), out_vec.data(), &out_len, in_vec.data(), in_len), ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED);
  CHECK_ERROR(EVP_EncryptFinal(ctx.get(), out_vec.data(), &out_len), ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED);
  CHECK_ERROR(EVP_DecryptUpdate(ctx.get(), out_vec.data(), &out_len, in_vec.data(), in_len), ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED);
  CHECK_ERROR(EVP_DecryptFinal(ctx.get(), out_vec.data(), &out_len), ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED);
}

// When |out| is non-NULL, |EVP_DecryptUpdate| must write exactly |*out_len|
// bytes and leave the remaining bytes unmodified.
TEST(CipherTest, DecryptUpdateWritesOnlyReportedBytes) {
  static const uint8_t kCanary = 0xab;
  const EVP_CIPHER *kCiphers[] = {EVP_aes_128_cbc(), EVP_aes_256_cbc(),
                                  EVP_aes_128_ecb(), EVP_aes_256_ecb(),
                                  EVP_des_ede3_cbc()};
  static const size_t kInputLens[] = {0, 1, 7, 8, 15, 16, 17, 31, 32, 33, 64};
  // Zero indicates a single-shot call.
  static const size_t kChunkSizes[] = {0, 1, 2, 7, 8, 15, 16, 17, 31, 32, 64};

  for (const EVP_CIPHER *cipher : kCiphers) {
    SCOPED_TRACE(EVP_CIPHER_nid(cipher));
    const size_t block_size = EVP_CIPHER_block_size(cipher);
    const std::vector<uint8_t> key(EVP_CIPHER_key_length(cipher), 'k');
    const std::vector<uint8_t> iv(EVP_CIPHER_iv_length(cipher), 'i');
    const uint8_t *iv_ptr = iv.empty() ? nullptr : iv.data();

    for (size_t in_len : kInputLens) {
      SCOPED_TRACE(in_len);
      // Every plaintext and padding byte is smaller than |kCanary|, so any byte
      // written past |*out_len| is detectable.
      std::vector<uint8_t> plaintext(in_len);
      for (size_t i = 0; i < in_len; i++) {
        plaintext[i] = static_cast<uint8_t>(i & 0x7f);
      }

      std::vector<uint8_t> ciphertext(in_len + block_size);
      int len, total;
      {
        bssl::ScopedEVP_CIPHER_CTX ctx;
        ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), cipher, /*impl=*/nullptr,
                                       key.data(), iv_ptr));
        ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), ciphertext.data(), &len,
                                      plaintext.data(),
                                      static_cast<int>(in_len)));
        total = len;
        ASSERT_TRUE(
            EVP_EncryptFinal_ex(ctx.get(), ciphertext.data() + total, &len));
        total += len;
        ciphertext.resize(static_cast<size_t>(total));
      }

      for (size_t chunk_size : kChunkSizes) {
        SCOPED_TRACE(chunk_size);
        bssl::ScopedEVP_CIPHER_CTX ctx;
        ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), cipher, /*impl=*/nullptr,
                                       key.data(), iv_ptr));

        std::vector<uint8_t> decrypted;
        size_t offset = 0;
        while (offset < ciphertext.size()) {
          const size_t todo =
              chunk_size == 0
                  ? ciphertext.size()
                  : std::min(chunk_size, ciphertext.size() - offset);
          // Over-allocate and fill with a canary, so that writes past
          // |*out_len| show up as a test failure rather than as heap
          // corruption.
          std::vector<uint8_t> out(todo + 2 * block_size, kCanary);
          int out_len;
          ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), out.data(), &out_len,
                                        ciphertext.data() + offset,
                                        static_cast<int>(todo)));
          ASSERT_GE(out_len, 0);
          // The documented output buffer requirement must be sufficient.
          EXPECT_LE(static_cast<size_t>(out_len), todo + block_size - 1);
          for (size_t i = static_cast<size_t>(out_len); i < out.size(); i++) {
            ASSERT_EQ(kCanary, out[i])
                << "EVP_DecryptUpdate wrote " << i - out_len + 1
                << " byte(s) past *out_len = " << out_len;
          }
          decrypted.insert(decrypted.end(), out.begin(), out.begin() + out_len);
          offset += todo;
        }

        std::vector<uint8_t> out(block_size, kCanary);
        int out_len;
        ASSERT_TRUE(EVP_DecryptFinal_ex(ctx.get(), out.data(), &out_len));
        decrypted.insert(decrypted.end(), out.begin(), out.begin() + out_len);
        EXPECT_EQ(Bytes(plaintext), Bytes(decrypted));
      }
    }
  }
}

// |EVP_EncryptUpdate| and |EVP_EncryptFinal_ex| must also write exactly
// |*out_len| bytes to |out|; |EVP_DecryptUpdate| relies on this to write the
// withheld block into the fixed-size |ctx->final|. Ciphertext is pseudorandom,
// so a stray write could match the canary by chance; repeating the
// deterministic encryption under a second canary value removes the false pass.
TEST(CipherTest, EncryptUpdateWritesOnlyReportedBytes) {
  static const uint8_t kCanaries[] = {0xab, 0x54};
  const EVP_CIPHER *kCiphers[] = {EVP_aes_128_cbc(),  EVP_aes_256_cbc(),
                                  EVP_aes_128_ecb(),  EVP_aes_256_ecb(),
                                  EVP_des_ede3_cbc(), EVP_aes_128_ctr(),
                                  EVP_aes_128_gcm()};
  static const size_t kInputLens[] = {0, 1, 7, 8, 15, 16, 17, 31, 32, 33, 64};
  // Zero indicates a single-shot call.
  static const size_t kChunkSizes[] = {0, 1, 2, 7, 8, 15, 16, 17, 31, 32, 64};

  // A fixed array keeps |plaintext + offset| valid even for empty inputs. Direct
  // |EVP_Cipher| calls interpret a NULL AEAD input as finalization, while the
  // |EVP_*Update| APIs treat zero-length inputs as no-ops.
  uint8_t plaintext[64];
  for (size_t i = 0; i < sizeof(plaintext); i++) {
    plaintext[i] = static_cast<uint8_t>(i);
  }

  for (const EVP_CIPHER *cipher : kCiphers) {
    SCOPED_TRACE(EVP_CIPHER_nid(cipher));
    const size_t block_size = EVP_CIPHER_block_size(cipher);
    const std::vector<uint8_t> key(EVP_CIPHER_key_length(cipher), 'k');
    const std::vector<uint8_t> iv(EVP_CIPHER_iv_length(cipher), 'i');
    const uint8_t *iv_ptr = iv.empty() ? nullptr : iv.data();

    for (size_t in_len : kInputLens) {
      SCOPED_TRACE(in_len);
      ASSERT_LE(in_len, sizeof(plaintext));

      for (size_t chunk_size : kChunkSizes) {
        SCOPED_TRACE(chunk_size);
        for (uint8_t canary : kCanaries) {
          SCOPED_TRACE(static_cast<int>(canary));
          bssl::ScopedEVP_CIPHER_CTX ctx;
          ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), cipher, /*impl=*/nullptr,
                                         key.data(), iv_ptr));

          size_t offset = 0;
          do {
            const size_t remaining = in_len - offset;
            const size_t todo =
                chunk_size == 0 ? remaining : std::min(chunk_size, remaining);
            // Over-allocate and fill with a canary, so that writes past
            // |*out_len| show up as a test failure rather than as heap
            // corruption.
            std::vector<uint8_t> out(todo + 2 * block_size, canary);
            int out_len;
            ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), out.data(), &out_len,
                                          plaintext + offset,
                                          static_cast<int>(todo)));
            ASSERT_GE(out_len, 0);
            // The documented output buffer requirement must be sufficient.
            EXPECT_LE(static_cast<size_t>(out_len), todo + block_size - 1);
            for (size_t i = static_cast<size_t>(out_len); i < out.size(); i++) {
              ASSERT_EQ(canary, out[i])
                  << "EVP_EncryptUpdate wrote " << i - out_len + 1
                  << " byte(s) past *out_len = " << out_len;
            }
            offset += todo;
          } while (offset < in_len);

          std::vector<uint8_t> out(2 * block_size, canary);
          int out_len;
          ASSERT_TRUE(EVP_EncryptFinal_ex(ctx.get(), out.data(), &out_len));
          ASSERT_GE(out_len, 0);
          EXPECT_LE(static_cast<size_t>(out_len), block_size);
          for (size_t i = static_cast<size_t>(out_len); i < out.size(); i++) {
            ASSERT_EQ(canary, out[i])
                << "EVP_EncryptFinal_ex wrote " << i - out_len + 1
                << " byte(s) past *out_len = " << out_len;
          }
        }
      }
    }
  }
}

// Mock cipher whose |EVP_CTRL_INIT| handler always fails. It's needed to
// exercise the error paths in |EVP_CipherInit_ex| and |EVP_CIPHER_CTX_copy|.
// In addition, the mock needs |ctx_size| != 0, otherwise |cipher_data| is
// not allocated before the ctrl callback runs. This is needed below for
// InitErrorPathReleasesCipherData, to test |cipher_data| is free'd.
static int mock_failing_init(EVP_CIPHER_CTX *, const uint8_t *, const uint8_t *,
                             int) {
  return 1;
}

static int mock_failing_cipher(EVP_CIPHER_CTX *, uint8_t *, const uint8_t *,
                               size_t) {
  return 1;
}

static int mock_failing_ctrl(EVP_CIPHER_CTX *, int type, int, void *) {
  if (type == EVP_CTRL_INIT) {
    return 0;
  }
  return -1;
}

static int mock_failing_copy_ctrl(EVP_CIPHER_CTX *, int type, int, void *) {
  if (type == EVP_CTRL_INIT) {
    return 1;
  }
  if (type == EVP_CTRL_COPY) {
    return 0;
  }
  return -1;
}

static const EVP_CIPHER kFailingInitCipher = {
  NID_undef,
  1,
  16,
  0,
  128,
  EVP_CIPH_STREAM_CIPHER | EVP_CIPH_CTRL_INIT,
  mock_failing_init,
  mock_failing_cipher,
  nullptr,
  mock_failing_ctrl,
};

static const EVP_CIPHER kFailingCopyCipher = {
  NID_undef,
  1,
  16,
  0,
  128,
  EVP_CIPH_STREAM_CIPHER | EVP_CIPH_CTRL_INIT | EVP_CIPH_CUSTOM_COPY,
  mock_failing_init,
  mock_failing_cipher,
  nullptr,
  mock_failing_copy_ctrl,
};

// On |EVP_CipherInit_ex| error path at |EVP_CTRL_INIT|, the context must not be
// left with an orphaned |cipher_data|. Otherwise a subsequent
// |EVP_CipherInit_ex| call on the same context would overwrite and leak it. Not
// exactly how one would probably use this API, but who knows.
TEST(CipherTest, InitErrorPathReleasesCipherData) {
  bssl::UniquePtr<EVP_CIPHER_CTX> ctx(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(ctx);

  std::vector<uint8_t> key(16, 0);
  EXPECT_FALSE(EVP_CipherInit_ex(ctx.get(), &kFailingInitCipher, nullptr,
                                 key.data(), nullptr, 1));
  EXPECT_EQ(ctx->cipher, nullptr);
  EXPECT_EQ(ctx->cipher_data, nullptr);

  // A follow-up init with a real cipher must still work and must not depend on
  // leaked state from the failed attempt.
  EXPECT_TRUE(EVP_CipherInit_ex(ctx.get(), EVP_aes_128_ecb(), nullptr,
                                key.data(), nullptr, 1));
}

// |EVP_CIPHER_CTX_copy| shares the same shape of error path for
// |EVP_CTRL_COPY| failures as |EVP_CTRL_INIT| above. The destination's
// |cipher_data| must not be orphaned when the custom copy callback fails.
TEST(CipherTest, CopyErrorPathReleasesCipherData) {
  bssl::UniquePtr<EVP_CIPHER_CTX> src(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(src);
  std::vector<uint8_t> key(16, 0);
  ASSERT_TRUE(EVP_CipherInit_ex(src.get(), &kFailingCopyCipher, nullptr,
                                key.data(), nullptr, 1));

  bssl::UniquePtr<EVP_CIPHER_CTX> dst(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(dst);
  EXPECT_FALSE(EVP_CIPHER_CTX_copy(dst.get(), src.get()));
  EXPECT_EQ(dst->cipher, nullptr);
  EXPECT_EQ(dst->cipher_data, nullptr);

  // A follow-up init with a real cipher on |dst| must still work and must not
  // depend on leaked state from the failed copy.
  EXPECT_TRUE(EVP_CipherInit_ex(dst.get(), EVP_aes_128_ecb(), nullptr,
                                key.data(), nullptr, 1));
}

TEST(CipherTest, AESXTSRejectsMultipleDataUnitsWithoutReinit) {
  std::vector<uint8_t> key(64, 0);
  key[32] = 1;
  std::vector<uint8_t> iv(16, 0);
  std::vector<uint8_t> short_input(15, 0);
  std::vector<uint8_t> input(32, 0);
  std::vector<uint8_t> output(32, 0);

  for (int encrypt : {0, 1}) {
    bssl::UniquePtr<EVP_CIPHER_CTX> ctx(EVP_CIPHER_CTX_new());
    ASSERT_TRUE(ctx);
    ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), EVP_aes_256_xts(), nullptr,
                                  key.data(), iv.data(), encrypt));

    int out_len = -1;
    ASSERT_TRUE(
        EVP_CipherUpdate(ctx.get(), nullptr, &out_len, nullptr, 0));
    EXPECT_EQ(out_len, 0);

    ASSERT_TRUE(EVP_CipherUpdate(ctx.get(), output.data(), &out_len,
                                 input.data(), input.size()));
    EXPECT_EQ(out_len, static_cast<int>(input.size()));

    bssl::UniquePtr<EVP_CIPHER_CTX> copy(EVP_CIPHER_CTX_new());
    ASSERT_TRUE(copy);
    ASSERT_TRUE(EVP_CIPHER_CTX_copy(copy.get(), ctx.get()));
    EXPECT_FALSE(EVP_CipherUpdate(copy.get(), output.data(), &out_len,
                                  input.data(), input.size()));
    EXPECT_EQ(ERR_GET_REASON(ERR_peek_last_error()),
              CIPHER_R_INVALID_OPERATION);
    ERR_clear_error();

    // Neither operation permits key/IV reuse.
    ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), nullptr, nullptr, nullptr, nullptr,
                                  encrypt));
    ASSERT_TRUE(
        EVP_CipherUpdate(ctx.get(), nullptr, &out_len, nullptr, 0));
    EXPECT_EQ(out_len, 0);

    out_len = -1;
    EXPECT_FALSE(EVP_CipherUpdate(ctx.get(), output.data(), &out_len,
                                  input.data(), input.size()));
    EXPECT_EQ(out_len, 0);
    ERR_clear_error();

    // A new IV permits another data unit.
    iv[0]++;
    ASSERT_TRUE(EVP_CipherInit_ex(ctx.get(), nullptr, nullptr, nullptr,
                                  iv.data(), encrypt));
    ASSERT_TRUE(EVP_CipherUpdate(ctx.get(), output.data(), &out_len,
                                 input.data(), input.size()));
    EXPECT_EQ(out_len, static_cast<int>(input.size()));

    // An |EVP_CipherUpdate| that does not consume the context, such as for the
    // short input below, requires |EVP_CipherInit_ex|. Key and IV may be NULL.
    bssl::UniquePtr<EVP_CIPHER_CTX> failed_ctx(EVP_CIPHER_CTX_new());
    ASSERT_TRUE(failed_ctx);
    ASSERT_TRUE(EVP_CipherInit_ex(failed_ctx.get(), EVP_aes_256_xts(), nullptr,
                                  key.data(), iv.data(), encrypt));
    out_len = -1;
    EXPECT_FALSE(EVP_CipherUpdate(failed_ctx.get(), output.data(), &out_len,
                                  short_input.data(), short_input.size()));
    EXPECT_EQ(out_len, 0);
    ERR_clear_error();
    ASSERT_TRUE(EVP_CipherInit_ex(failed_ctx.get(), nullptr, nullptr, nullptr,
                                  nullptr, encrypt));
    ASSERT_TRUE(EVP_CipherUpdate(failed_ctx.get(), output.data(), &out_len,
                                 input.data(), input.size()));
    EXPECT_EQ(out_len, static_cast<int>(input.size()));
  }
}

// Regression test: an RC2 key length above the 128-byte maximum must be
// clamped, not narrowed to a negative |int| that bypasses the clamp and drives
// an out-of-bounds write in the key expansion.
TEST(CipherTest, RC2OversizedKeyLengthClamped) {
  bssl::UniquePtr<EVP_CIPHER_CTX> ctx(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(ctx);
  ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), EVP_rc2_cbc(), nullptr, nullptr,
                                 nullptr));
  ASSERT_TRUE(EVP_CIPHER_CTX_set_key_length(ctx.get(), 0x80000000u));
  uint8_t key[128] = {0};  // >=128 so the clamped read stays in bounds
  uint8_t iv[8] = {0};
  // cipher==NULL preserves the custom key length; re-passing it would reset to
  // the 16-byte default.
  EXPECT_TRUE(EVP_EncryptInit_ex(ctx.get(), nullptr, nullptr, key, iv));
}

struct CipherInfo {
  const char *name;
  const EVP_CIPHER *(*func)(void);
};

static const CipherInfo kAllCiphers[] = {
    {"AES-128-ECB", EVP_aes_128_ecb},
    {"AES-128-CBC", EVP_aes_128_cbc},
    {"AES-128-CTR", EVP_aes_128_ctr},
    {"AES-128-OFB", EVP_aes_128_ofb},
    {"AES-128-GCM", EVP_aes_128_gcm},
    {"AES-128-CCM", EVP_aes_128_ccm},
    {"AES-192-ECB", EVP_aes_192_ecb},
    {"AES-192-CBC", EVP_aes_192_cbc},
    {"AES-192-CTR", EVP_aes_192_ctr},
    {"AES-192-OFB", EVP_aes_192_ofb},
    {"AES-192-GCM", EVP_aes_192_gcm},
    {"AES-192-CCM", EVP_aes_192_ccm},
    {"AES-256-ECB", EVP_aes_256_ecb},
    {"AES-256-CBC", EVP_aes_256_cbc},
    {"AES-256-CTR", EVP_aes_256_ctr},
    {"AES-256-OFB", EVP_aes_256_ofb},
    {"AES-256-GCM", EVP_aes_256_gcm},
    {"AES-256-CCM", EVP_aes_256_ccm},
    {"AES-256-XTS", EVP_aes_256_xts},
    {"DES-CBC", EVP_des_cbc},
    {"DES-ECB", EVP_des_ecb},
    {"DES-EDE", EVP_des_ede},
    {"DES-EDE3", EVP_des_ede3},
    {"DES-EDE-CBC", EVP_des_ede_cbc},
    {"DES-EDE3-CBC", EVP_des_ede3_cbc},
    {"ChaCha20-Poly1305", EVP_chacha20_poly1305},
};

class RandomizedCipherTest : public testing::TestWithParam<CipherInfo> {};

INSTANTIATE_TEST_SUITE_P(
    All, RandomizedCipherTest, testing::ValuesIn(kAllCiphers),
    [](const testing::TestParamInfo<CipherInfo> &info) -> std::string {
      std::string name = info.param.name;
      std::replace(name.begin(), name.end(), '-', '_');
      return name;
    });

TEST_P(RandomizedCipherTest, EncryptDecrypt) {
  if (runtimeEmulationIsIntelSde() && addressSanitizerIsEnabled()) {
    GTEST_SKIP() << "Test not supported under Intel SDE + ASAN";
  }

  // This is an arbitrary max input size that I chose such that
  // the test runs for about 2 seconds.
  const size_t max_input_size = 1601;
  const size_t num_tests_per_input_size = 10;

  const EVP_CIPHER *cipher = GetParam().func();
  ASSERT_TRUE(cipher);

  const size_t key_len = EVP_CIPHER_key_length(cipher);
  const size_t iv_len = EVP_CIPHER_iv_length(cipher);
  const size_t block_size = EVP_CIPHER_block_size(cipher);
  const uint32_t mode = EVP_CIPHER_mode(cipher);
  const bool is_aead = EVP_CIPHER_flags(cipher) & EVP_CIPH_FLAG_AEAD_CIPHER;
  const bool is_ccm = mode == EVP_CIPH_CCM_MODE;
  const bool is_xts = mode == EVP_CIPH_XTS_MODE;

  for (size_t pt_len = 0; pt_len <= max_input_size; pt_len++) {
    // Filter based on cipher mode constraints.
    if (is_xts && pt_len < 16) {
      continue;  // XTS requires at least 16 bytes
    }
    if (is_ccm && pt_len == 0) {
      continue;  // CCM requires non-empty plaintext for tag
    }
    if ((mode == EVP_CIPH_ECB_MODE || mode == EVP_CIPH_CBC_MODE) &&
        pt_len % block_size != 0) {
      continue;  // Block modes without padding require aligned input
    }

    for (size_t i = 0; i < num_tests_per_input_size; i++) {

      // Generate random key, IV, plaintext, aad.
      std::vector<uint8_t> key(key_len);
      std::vector<uint8_t> iv(iv_len);
      std::vector<uint8_t> plaintext(pt_len);
      std::vector<uint8_t> aad;

      RAND_bytes(key.data(), key_len);
      if (iv_len > 0) {
        RAND_bytes(iv.data(), iv_len);
      }
      if (pt_len > 0) {
        RAND_bytes(plaintext.data(), pt_len);
      }
      if (is_aead) {
        aad.resize(16);
        RAND_bytes(aad.data(), aad.size());
      }

      // Encrypt
      bssl::UniquePtr<EVP_CIPHER_CTX> ctx(EVP_CIPHER_CTX_new());
      ASSERT_TRUE(ctx);
      ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), cipher, nullptr, nullptr, nullptr));
      if (!is_xts) {
        ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
      }

      if (is_ccm) {
        ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG, 16, nullptr));
      }

      ASSERT_TRUE(EVP_EncryptInit_ex(ctx.get(), nullptr, nullptr, key.data(),
                                     iv_len > 0 ? iv.data() : nullptr));

      if (is_ccm) {
        int len = 0;
        ASSERT_TRUE(EVP_CipherUpdate(ctx.get(), nullptr, &len, nullptr, pt_len));
      }

      if (!aad.empty()) {
        int len = 0;
        ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), nullptr, &len, aad.data(), aad.size()));
      }

      size_t max_ct_len = pt_len + block_size;
      std::vector<uint8_t> ciphertext(max_ct_len);
      int out_len = 0;
      if (pt_len > 0) {
        ASSERT_TRUE(EVP_EncryptUpdate(ctx.get(), ciphertext.data(), &out_len,
                                      plaintext.data(), pt_len));
      }
      size_t ct_len = out_len;

      int final_len = 0;
      ASSERT_TRUE(EVP_EncryptFinal_ex(ctx.get(), ciphertext.data() + ct_len, &final_len));
      ct_len += final_len;
      ciphertext.resize(ct_len);

      std::vector<uint8_t> tag;
      if (is_aead) {
        tag.resize(16);
        ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_GET_TAG,
                                        tag.size(), tag.data()));
      }

      // Decrypt
      ctx.reset(EVP_CIPHER_CTX_new());
      ASSERT_TRUE(ctx);
      ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), cipher, nullptr, nullptr, nullptr));
      if (!is_xts) {
        ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
      }

      if (is_aead) {
        ASSERT_TRUE(EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG,
                                        tag.size(), tag.data()));
      }

      ASSERT_TRUE(EVP_DecryptInit_ex(ctx.get(), nullptr, nullptr, key.data(),
                                     iv_len > 0 ? iv.data() : nullptr));

      if (is_ccm) {
        int len = 0;
        ASSERT_TRUE(EVP_CipherUpdate(ctx.get(), nullptr, &len, nullptr, ct_len));
      }

      if (!aad.empty()) {
        int len = 0;
        ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), nullptr, &len, aad.data(), aad.size()));
      }

      std::vector<uint8_t> decrypted(ct_len + block_size);
      out_len = 0;
      if (ct_len > 0) {
        int ret = EVP_DecryptUpdate(ctx.get(), decrypted.data(), &out_len,
                                    ciphertext.data(), ct_len);
        ASSERT_TRUE(ret);
      }
      size_t dec_len = out_len;

      final_len = 0;
      ASSERT_TRUE(EVP_DecryptFinal_ex(ctx.get(), decrypted.data() + dec_len, &final_len));
      dec_len += final_len;
      decrypted.resize(dec_len);

      // Verify the original plaintext is the same as the decrypted one.
      EXPECT_EQ(Bytes(plaintext), Bytes(decrypted));
    }
  }
}
