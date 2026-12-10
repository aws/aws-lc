// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <stddef.h>
#include <stdint.h>

#include <string>
#include <vector>

#include <gtest/gtest.h>

#include <openssl/digest.h>
#include <openssl/ec.h>
#include <openssl/err.h>
#include <openssl/kdf.h>
#include <openssl/service_indicator.h>
#include <openssl/sha.h>

#include "../test/file_test.h"
#include "../test/test_util.h"

namespace {

constexpr uint8_t kZ[] = {0x00, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06,
                          0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e};
constexpr uint8_t kInfo[] = {0x61, 0x00, 0x62, 0x80, 0xff};

// x963kdf_tests.txt is the NIST CAVS 12.0 ANS X9.63-2001 sample file,
// ansx963_2001.rsp, unmodified from:
// https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/components/800-135testvectors/ansx963_2001.zip
TEST(X963KDFTest, CavsVectors) {
  FileTestGTest("crypto/ecdh_extra/x963kdf_tests.txt", [](FileTest *t) {
    const EVP_MD *md = nullptr;
    if (t->HasInstruction("SHA-1")) {
      md = EVP_sha1();
    } else if (t->HasInstruction("SHA-224")) {
      md = EVP_sha224();
    } else if (t->HasInstruction("SHA-256")) {
      md = EVP_sha256();
    } else if (t->HasInstruction("SHA-384")) {
      md = EVP_sha384();
    } else if (t->HasInstruction("SHA-512")) {
      md = EVP_sha512();
    }
    ASSERT_TRUE(md) << "Unknown hash in the test input";

    // Each group gives its lengths in bits. The 521-bit Z is encoded in 66
    // bytes, including its leading zero byte.
    std::string z_bits, info_bits, key_data_bits;
    ASSERT_TRUE(t->GetInstruction(&z_bits, "shared secret length"));
    ASSERT_TRUE(t->GetInstruction(&info_bits, "SharedInfo length"));
    ASSERT_TRUE(t->GetInstruction(&key_data_bits, "key data length"));
    std::vector<uint8_t> z, info, expected;
    t->IgnoreAttribute("COUNT");
    ASSERT_TRUE(t->GetBytes(&z, "Z"));
    ASSERT_TRUE(t->GetBytes(&info, "SharedInfo"));
    ASSERT_TRUE(t->GetBytes(&expected, "key_data"));
    ASSERT_EQ((std::stoul(z_bits) + 7) / 8, z.size());
    ASSERT_EQ(std::stoul(info_bits) / 8, info.size());
    ASSERT_EQ(std::stoul(key_data_bits) / 8, expected.size());
    const uint8_t *info_ptr = info.empty() ? nullptr : info.data();

    constexpr uint8_t kSentinel = 0xa5;
    // A whole digest of padding catches a missed truncation without a buffer
    // overrun in the test itself.
    const std::vector<uint8_t> guard(EVP_MAX_MD_SIZE, kSentinel);
    const size_t block_len = EVP_MD_size(md);
    for (size_t out_len :
         {expected.size(), block_len - 1, block_len, block_len + 1}) {
      if (out_len > expected.size()) {
        continue;
      }
      SCOPED_TRACE(out_len);
      std::vector<uint8_t> out(1 + out_len + guard.size(), kSentinel);
      ASSERT_EQ(1, ECDH_KDF_X9_62(out.data() + 1, out_len, z.data(), z.size(),
                                  info_ptr, info.size(), md));
      EXPECT_EQ(Bytes(expected.data(), out_len),
                Bytes(out.data() + 1, out_len));
      EXPECT_EQ(kSentinel, out.front());
      EXPECT_EQ(Bytes(guard), Bytes(out.data() + 1 + out_len, guard.size()));
    }
  });
}

TEST(X963KDFTest, CounterEncodingAndPlacement) {
  // OpenSSL 3 X963KDF and SSKDF outputs for SHA-256, kZ, and kInfo.
  constexpr char kX963FirstBlocks[] =
      "79d6a14b4c74c76c5b0b41e0c7c60cb10fe256006b01d7779518d38d3afa49d70"
      "e5afc83d3139a70b72e8f1daa417e5d5373c95c849e058c2e2d665d2897884b";
  constexpr char kX963CarryBlocks[] =
      "e9e8047c717ca55fddccdd1eb392a83d2fcbf73b29fe3e640f2e74b41257e79b"
      "fbfcea8e83bbb11e6048c9d5e5d3356f4a85e16e35d94ddc8757066c88448d22";
  constexpr char kSSKDFFirstBlocks[] =
      "056f2fcc4f42be5fa966dae0e7d0a1b1b3078d72d989aaf63a164b87138620565"
      "78ae061ea3c1b96784d57ff1523f86dbf87e79cb1aa372db655d01929b3c00e";
  constexpr size_t kBlockLen = SHA256_DIGEST_LENGTH;
  const EVP_MD *md = EVP_sha256();
  uint8_t out[256 * kBlockLen];
  ASSERT_EQ(1, ECDH_KDF_X9_62(out, sizeof(out), kZ, sizeof(kZ), kInfo,
                              sizeof(kInfo), md));
  EXPECT_EQ(Bytes(HexToBytes(kX963FirstBlocks)), Bytes(out, 2 * kBlockLen));
  // The one-based counters for blocks 255 and 256 are 000000ff and 00000100.
  EXPECT_EQ(Bytes(HexToBytes(kX963CarryBlocks)),
            Bytes(out + 254 * kBlockLen, 2 * kBlockLen));

  // SSKDF puts the counter before Z, whereas X9.63 puts it after Z.
  uint8_t sskdf[2 * kBlockLen];
  ASSERT_EQ(1, SSKDF_digest(sskdf, sizeof(sskdf), md, kZ, sizeof(kZ), kInfo,
                            sizeof(kInfo)));
  EXPECT_EQ(Bytes(HexToBytes(kSSKDFFirstBlocks)), Bytes(sskdf));
}

TEST(X963KDFTest, RejectsInvalidArguments) {
  const EVP_MD *md = EVP_sha256();
  uint8_t out[SHA256_DIGEST_LENGTH];
  EXPECT_EQ(0, ECDH_KDF_X9_62(nullptr, sizeof(out), kZ, sizeof(kZ), kInfo,
                              sizeof(kInfo), md));
  EXPECT_EQ(0,
            ECDH_KDF_X9_62(out, 0, kZ, sizeof(kZ), kInfo, sizeof(kInfo), md));
  EXPECT_EQ(0, ECDH_KDF_X9_62(out, sizeof(out), kZ, sizeof(kZ), kInfo,
                              sizeof(kInfo), nullptr));
  EXPECT_EQ(0, ECDH_KDF_X9_62(out, sizeof(out), nullptr, sizeof(kZ), kInfo,
                              sizeof(kInfo), md));
  EXPECT_EQ(0,
            ECDH_KDF_X9_62(out, sizeof(out), kZ, 0, kInfo, sizeof(kInfo), md));
  EXPECT_EQ(0, ECDH_KDF_X9_62(out, sizeof(out), kZ, sizeof(kZ), nullptr,
                              sizeof(kInfo), md));
  for (const EVP_MD *unsupported :
       {EVP_md5(), EVP_sha512_256(), EVP_sha3_256()}) {
    SCOPED_TRACE(EVP_MD_type(unsupported));
    EXPECT_EQ(0, ECDH_KDF_X9_62(out, sizeof(out), kZ, sizeof(kZ), kInfo,
                                sizeof(kInfo), unsupported));
  }
  ERR_clear_error();
}

TEST(X963KDFTest, RejectsOversizedLengths) {
  constexpr size_t kTooLong = (size_t{1} << 30) + 1;
  const EVP_MD *md = EVP_sha256();
  uint8_t out[SHA256_DIGEST_LENGTH];
  // An oversized length must be rejected before accessing the buffer.
  EXPECT_EQ(0, ECDH_KDF_X9_62(out, kTooLong, kZ, sizeof(kZ), kInfo,
                              sizeof(kInfo), md));
  EXPECT_EQ(0, ECDH_KDF_X9_62(out, sizeof(out), kZ, kTooLong, kInfo,
                              sizeof(kInfo), md));
  EXPECT_EQ(
      0, ECDH_KDF_X9_62(out, sizeof(out), kZ, sizeof(kZ), kInfo, kTooLong, md));
  ERR_clear_error();
}

#if defined(AWSLC_FIPS)
TEST(X963KDFTest, ServiceIndicator) {
  uint8_t out[EVP_MAX_MD_SIZE + 1];
  for (const EVP_MD *md :
       {EVP_sha1(), EVP_sha224(), EVP_sha256(), EVP_sha384(), EVP_sha512()}) {
    SCOPED_TRACE(EVP_MD_type(md));
    const uint64_t before = FIPS_service_indicator_before_call();
    const int ret = ECDH_KDF_X9_62(out, sizeof(out), kZ, sizeof(kZ), kInfo,
                                   sizeof(kInfo), md);
    EXPECT_EQ(before, FIPS_service_indicator_after_call());
    EXPECT_EQ(1, ret);
  }

  const uint64_t before_failure = FIPS_service_indicator_before_call();
  const int ret = ECDH_KDF_X9_62(out, sizeof(out), kZ, sizeof(kZ), nullptr, 1,
                                 EVP_sha256());
  EXPECT_EQ(before_failure, FIPS_service_indicator_after_call());
  EXPECT_EQ(0, ret);
  ERR_clear_error();

  // A standalone approved SHA-256 must still advance the same thread's
  // indicator, so the calls above must not have left it locked.
  const uint64_t before_sha = FIPS_service_indicator_before_call();
  uint8_t *result = SHA256(kZ, sizeof(kZ), out);
  EXPECT_EQ(before_sha + 1, FIPS_service_indicator_after_call());
  EXPECT_EQ(out, result);
}
#endif

}  // namespace
