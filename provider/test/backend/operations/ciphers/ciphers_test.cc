// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <gtest/gtest.h>

#include <openssl/cipher.h>

#include <stddef.h>

#include <string>
#include <vector>

#include "boundary/ciphers.h"
#include "boundary/operations/aes.h"

namespace {

struct UpdateCase {
  const char *name;
  const void *(*cipher)(void);
  int encrypt;
  int padding;
};

const UpdateCase kUpdateCases[] = {
    {"cbc_encrypt", awslc_prov_be_aes_128_cbc_evp_cipher, 1, 1},
    {"cbc_decrypt_unpadding", awslc_prov_be_aes_128_cbc_evp_cipher, 0, 1},
    {"cbc_decrypt_unpadded", awslc_prov_be_aes_128_cbc_evp_cipher, 0, 0},
    {"ctr", awslc_prov_be_aes_128_ctr_evp_cipher, 1, 1},
};

class CipherUpdateSizeTest : public ::testing::TestWithParam<UpdateCase> {};

// Each update reports exactly the capacity AWS-LC writes, is refused one byte
// short of it without consuming input, then runs in that capacity without
// writing past it. The chunks cross and land on block boundaries, so
// decryption exercises the withheld final block.
TEST_P(CipherUpdateSizeTest, StaysWithinReportedCapacity) {
  const UpdateCase &c = GetParam();
  const std::vector<unsigned char> key(16, 0x2a);
  const std::vector<unsigned char> iv(16, 0x17);
  const std::vector<size_t> kChunks = {1, 15, 16, 17, 31, 32, 0};
  const unsigned char kCanary = 0xa5;
  std::vector<unsigned char> in(256, 0x5c);
  void *ctx = awslc_prov_be_cipher_new(c.cipher());
  ASSERT_NE(nullptr, ctx);
  ASSERT_TRUE(awslc_prov_be_cipher_init(ctx, key.data(), key.size(), iv.data(),
                                        iv.size(), c.encrypt));
  ASSERT_TRUE(awslc_prov_be_cipher_set_padding(ctx, c.padding));

  // AWS-LC directly, as the reference for what each update produces.
  EVP_CIPHER_CTX *reference = EVP_CIPHER_CTX_new();
  ASSERT_NE(nullptr, reference);
  ASSERT_TRUE(EVP_CipherInit_ex(reference,
                                static_cast<const EVP_CIPHER *>(c.cipher()),
                                nullptr, key.data(), iv.data(), c.encrypt));
  ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(reference, c.padding));

  size_t offset = 0;
  for (size_t chunk : kChunks) {
    SCOPED_TRACE(chunk);
    std::vector<unsigned char> expected(chunk + 32);
    int expected_len = 0;
    ASSERT_TRUE(EVP_CipherUpdate(reference, expected.data(), &expected_len,
                                 in.data() + offset, (int)chunk));
    expected.resize(expected_len);

    size_t capacity = 0;
    std::vector<unsigned char> probe(1);
    if (!awslc_prov_be_cipher_update(ctx, probe.data(), &capacity, 0,
                                     in.data() + offset, chunk)) {
      ASSERT_EQ(static_cast<size_t>(expected_len), capacity);
      ASSERT_GT(capacity, 0u);
      EXPECT_FALSE(awslc_prov_be_cipher_update(ctx, probe.data(), &capacity,
                                               capacity - 1, in.data() + offset,
                                               chunk));
    } else {
      ASSERT_EQ(0, expected_len) << "ran with no room";
      offset += chunk;
      continue;
    }
    std::vector<unsigned char> out(capacity + 16, kCanary);
    size_t written = 0;
    ASSERT_TRUE(awslc_prov_be_cipher_update(ctx, out.data(), &written, capacity,
                                            in.data() + offset, chunk));
    EXPECT_EQ(std::vector<unsigned char>(16, kCanary),
              std::vector<unsigned char>(out.begin() + capacity, out.end()));
    out.resize(written);
    EXPECT_EQ(expected, out);
    offset += chunk;
  }
  EVP_CIPHER_CTX_free(reference);
  awslc_prov_be_cipher_free(ctx);
}

INSTANTIATE_TEST_SUITE_P(Ciphers, CipherUpdateSizeTest,
                         testing::ValuesIn(kUpdateCases),
                         [](const testing::TestParamInfo<UpdateCase> &info) {
                           return std::string(info.param.name);
                         });

// Padding turned off while a decryption holds a block: the next update, or
// else final, reports room for that block too and refuses a byte less.
TEST(CipherHeldBlockTest, ReportsRoomForBlockReleasedUnpadded) {
  const std::vector<unsigned char> key(16, 0x2a);
  const std::vector<unsigned char> iv(16, 0x17);
  const std::vector<unsigned char> in(16, 0x5c);
  unsigned char out[32];
  for (int at_final : {0, 1}) {
    SCOPED_TRACE(at_final);
    const size_t room = at_final ? 16 : 32;
    size_t len = 0;
    void *ctx =
        awslc_prov_be_cipher_new(awslc_prov_be_aes_128_cbc_evp_cipher());
    ASSERT_NE(nullptr, ctx);
    ASSERT_TRUE(awslc_prov_be_cipher_init(ctx, key.data(), key.size(),
                                          iv.data(), iv.size(), 0));
    ASSERT_TRUE(awslc_prov_be_cipher_update(ctx, out, &len, sizeof(out),
                                            in.data(), in.size()));
    ASSERT_EQ(0u, len);
    ASSERT_TRUE(awslc_prov_be_cipher_set_padding(ctx, 0));
    if (at_final) {
      EXPECT_FALSE(awslc_prov_be_cipher_final(ctx, out, &len, room - 1));
      EXPECT_EQ(room, len);
      EXPECT_TRUE(awslc_prov_be_cipher_final(ctx, out, &len, room));
    } else {
      EXPECT_FALSE(awslc_prov_be_cipher_update(ctx, out, &len, room - 1,
                                               in.data(), in.size()));
      EXPECT_EQ(room, len);
      EXPECT_TRUE(awslc_prov_be_cipher_update(ctx, out, &len, room, in.data(),
                                              in.size()));
    }
    EXPECT_EQ(room, len);
    awslc_prov_be_cipher_free(ctx);
  }
}

}  // namespace
