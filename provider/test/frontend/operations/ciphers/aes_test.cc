// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include "test/frontend/operations/ciphers/ciphers_test.h"

#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/params.h>

#include <cctype>
#include <string>
#include <vector>

namespace awslc_provider_test {
namespace {

// The first two blocks of NIST SP 800-38A, appendix F.
constexpr char kPlaintext[] =
    "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51";
constexpr char kKey128[] = "2b7e151628aed2a6abf7158809cf4f3c";
constexpr char kKey192[] = "8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b";
constexpr char kKey256[] =
    "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4";
constexpr char kCbcIv[] = "000102030405060708090a0b0c0d0e0f";
constexpr char kCtrIv[] = "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff";

struct AesCase {
  const char *name;
  const char *key;
  const char *iv;
  const char *ciphertext;
};

constexpr AesCase kAesCases[] = {
    {"AES-128-ECB", kKey128, "",
     "3ad77bb40d7a3660a89ecaf32466ef97f5d3d58503b9699de785895a96fdbaaf"},
    {"AES-192-ECB", kKey192, "",
     "bd334f1d6e45f25ff712a214571fa5cc974104846d0ad3ad7734ecb3ecee4eef"},
    {"AES-256-ECB", kKey256, "",
     "f3eed1bdb5d2a03c064b5a7e3db181f8591ccb10d410ed26dc5ba74a31362870"},
    {"AES-128-CBC", kKey128, kCbcIv,
     "7649abac8119b246cee98e9b12e9197d5086cb9b507219ee95db113a917678b2"},
    {"AES-192-CBC", kKey192, kCbcIv,
     "4f021db243bc633d7178183a9fa071e8b4d9ada9ad7dedf4e5e738763f69145a"},
    {"AES-256-CBC", kKey256, kCbcIv,
     "f58c4c04d6e5f1ba779eabfb5f7bfbd69cfc4e967edb808d679f777bc6702c7d"},
    {"AES-128-CTR", kKey128, kCtrIv,
     "874d6191b620e3261bef6864990db6ce9806f66b7970fdff8617187bb9fffdff"},
    {"AES-192-CTR", kKey192, kCtrIv,
     "1abc932417521ca24f2b0459fe7e6e0b090339ec0aa6faefd5ccc2c6f4ce8e94"},
    {"AES-256-CTR", kKey256, kCtrIv,
     "601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c5"},
};

class AesTest : public ProviderTest,
                public ::testing::WithParamInterface<AesCase> {
 protected:
  CipherPtr Fetch(const char *propq) {
    return CipherPtr(EVP_CIPHER_fetch(libctx(), GetParam().name, propq));
  }
};

// Each row is bound to the AWS-LC cipher it names. Updates are split off the
// block grid so the result also depends on AWS-LC's partial-block buffering.
TEST_P(AesTest, EncryptsAndDecryptsKnownAnswer) {
  CipherPtr cipher = Fetch(kRequireAwslc);
  ASSERT_TRUE(cipher);
  const Bytes key = FromHex(GetParam().key);
  const Bytes iv = FromHex(GetParam().iv);
  const Bytes plaintext = FromHex(kPlaintext);
  const Bytes ciphertext = FromHex(GetParam().ciphertext);
  const std::vector<size_t> chunks = {1, 0, 18};

  Bytes out;
  ASSERT_TRUE(Crypt(cipher.get(), 1, key, iv, plaintext, 0, &out, chunks));
  EXPECT_EQ(ciphertext, out);
  ASSERT_TRUE(Crypt(cipher.get(), 0, key, iv, ciphertext, 0, &out, chunks));
  EXPECT_EQ(plaintext, out);
  EXPECT_EQ(0ul, ERR_peek_error());
}

// Everything libcrypto copies into the fetched EVP_CIPHER, which consumers
// read without asking the provider again.
TEST_P(AesTest, ReportsParametersLikeDefault) {
  CipherPtr ours = Fetch(kRequireAwslc);
  CipherPtr theirs = Fetch(kRequireDefault);
  ASSERT_TRUE(ours);
  ASSERT_TRUE(theirs);

  struct Report {
    unsigned int mode = 0;
    size_t keylen = 0, ivlen = 0, blocksize = 0;
    int aead = -1, custom_iv = -1, cts = -1, multiblock = -1, rand_key = -1;
  };
  auto report = [](EVP_CIPHER *cipher, Report *out) {
    OSSL_PARAM params[] = {
        OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_MODE, &out->mode),
        OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_KEYLEN, &out->keylen),
        OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_IVLEN, &out->ivlen),
        OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_BLOCK_SIZE,
                                    &out->blocksize),
        OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_AEAD, &out->aead),
        OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_CUSTOM_IV, &out->custom_iv),
        OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_CTS, &out->cts),
        OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_TLS1_MULTIBLOCK,
                                 &out->multiblock),
        OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_HAS_RAND_KEY,
                                 &out->rand_key),
        OSSL_PARAM_construct_end()};
    return EVP_CIPHER_get_params(cipher, params);
  };
  Report mine, default_report;
  ASSERT_TRUE(report(ours.get(), &mine));
  ASSERT_TRUE(report(theirs.get(), &default_report));
  EXPECT_EQ(default_report.mode, mine.mode);
  EXPECT_EQ(default_report.keylen, mine.keylen);
  EXPECT_EQ(default_report.ivlen, mine.ivlen);
  EXPECT_EQ(default_report.blocksize, mine.blocksize);
  EXPECT_EQ(default_report.aead, mine.aead);
  EXPECT_EQ(default_report.custom_iv, mine.custom_iv);
  EXPECT_EQ(default_report.cts, mine.cts);
  EXPECT_EQ(default_report.multiblock, mine.multiblock);
  EXPECT_EQ(default_report.rand_key, mine.rand_key);
  EXPECT_EQ(EVP_CIPHER_get_flags(theirs.get()),
            EVP_CIPHER_get_flags(ours.get()));
  EXPECT_EQ(Names(EVP_CIPHER_gettable_params(theirs.get())),
            Names(EVP_CIPHER_gettable_params(ours.get())));
}

std::string CaseName(const testing::TestParamInfo<AesCase> &info) {
  std::string name = info.param.name;
  for (char &c : name) {
    if (!isalnum(static_cast<unsigned char>(c))) {
      c = '_';
    }
  }
  return name;
}

INSTANTIATE_TEST_SUITE_P(Aes, AesTest, testing::ValuesIn(kAesCases), CaseName);

// Unaligned, so ECB and CBC pad and CTR ends on a partial block.
constexpr char kMessage[] = "aws-lc-provider gets the GOAT";

// Padding and partial blocks agree with default in both directions.
TEST_F(ProviderTest, AesInteroperatesWithDefault) {
  const Bytes message(kMessage, kMessage + sizeof(kMessage) - 1);
  for (const char *name : {"AES-128-ECB", "AES-192-CBC", "AES-256-CTR"}) {
    SCOPED_TRACE(name);
    CipherPtr ours(EVP_CIPHER_fetch(libctx(), name, kRequireAwslc));
    CipherPtr theirs(EVP_CIPHER_fetch(libctx(), name, kRequireDefault));
    ASSERT_TRUE(ours);
    ASSERT_TRUE(theirs);
    const Bytes key(EVP_CIPHER_get_key_length(ours.get()), 0x2a);
    const Bytes iv(EVP_CIPHER_get_iv_length(ours.get()), 0x17);

    Bytes ciphertext, plaintext;
    ASSERT_TRUE(Crypt(ours.get(), 1, key, iv, message, 1, &ciphertext));
    ASSERT_TRUE(Crypt(theirs.get(), 0, key, iv, ciphertext, 1, &plaintext));
    EXPECT_EQ(message, plaintext);

    ASSERT_TRUE(Crypt(theirs.get(), 1, key, iv, message, 1, &ciphertext));
    ASSERT_TRUE(Crypt(ours.get(), 0, key, iv, ciphertext, 1, &plaintext));
    EXPECT_EQ(message, plaintext);
  }
  EXPECT_EQ(0ul, ERR_peek_error());
}

}  // namespace
}  // namespace awslc_provider_test
