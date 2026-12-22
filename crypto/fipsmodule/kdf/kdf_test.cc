// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/digest.h>
#include <openssl/kdf.h>
#include <vector>
#include "../../test/file_test.h"
#include "../../test/test_util.h"

#include <gtest/gtest.h>

TEST(SSKDFTest, TestVectors) {
  FileTestGTest("crypto/fipsmodule/kdf/test/sskdf.txt", [](FileTest *t) {
    const EVP_MD *md;
    std::string hash;
    ASSERT_TRUE(t->GetAttribute(&hash, "HASH"));
    if (hash == "SHA1") {
      md = EVP_sha1();
    } else if (hash == "SHA-224") {
      md = EVP_sha224();
    } else if (hash == "SHA-256") {
      md = EVP_sha256();
    } else if (hash == "SHA-384") {
      md = EVP_sha384();
    } else if (hash == "SHA-512") {
      md = EVP_sha512();
    } else {
      FAIL() << "Unknown HASH=" + hash;
    }

    std::vector<uint8_t> secret, info, expect;

    ASSERT_TRUE(t->GetBytes(&secret, "SECRET"));
    if (t->HasAttribute("INFO")) {
      ASSERT_TRUE(t->GetBytes(&info, "INFO"));
    } else {
      info = std::vector<uint8_t>(0);
    }
    ASSERT_TRUE(t->GetBytes(&expect, "EXPECT"));

    std::vector<uint8_t> out(expect.size());

    std::string variant;
    ASSERT_TRUE(t->GetAttribute(&variant, "VARIANT"));
    if (variant == "DIGEST") {
      ASSERT_TRUE(SSKDF_digest(out.data(), out.size(), md, secret.data(),
                               secret.size(), info.data(), info.size()));
    } else if (variant == "HMAC") {
      if (t->HasAttribute("SALT")) {
        std::vector<uint8_t> salt;
        ASSERT_TRUE(t->GetBytes(&salt, "SALT"));
        ASSERT_TRUE(SSKDF_hmac(out.data(), out.size(), md, secret.data(),
                               secret.size(), info.data(), info.size(),
                               salt.data(), salt.size()));
      } else {
        ASSERT_TRUE(SSKDF_hmac(out.data(), out.size(), md, secret.data(),
                               secret.size(), info.data(), info.size(), NULL,
                               0));
      }
    }
    ASSERT_EQ(Bytes(expect.data(), expect.size()),
              Bytes(out.data(), out.size()));
  });
}

TEST(SSKDFTest, DigestNegativeTests) {
  const uint8_t secret[16] = {0};
  std::vector<uint8_t> out(16);

  // NULL output
  ASSERT_FALSE(SSKDF_digest(NULL, out.size(), EVP_sha256(), &secret[0],
                            sizeof(secret), NULL, 0));

  // zero-length output
  ASSERT_FALSE(SSKDF_digest(out.data(), 0, EVP_sha256(), &secret[0],
                            sizeof(secret), NULL, 0));

  // NULL digest
  ASSERT_FALSE(SSKDF_digest(out.data(), out.size(), NULL, &secret[0],
                            sizeof(secret), NULL, 0));

  // NULL secret
  ASSERT_FALSE(
      SSKDF_digest(out.data(), out.size(), EVP_sha256(), NULL, 0, NULL, 0));

  // zero-length secret
  ASSERT_FALSE(SSKDF_digest(out.data(), out.size(), EVP_sha256(), &secret[0], 0,
                            NULL, 0));
}

TEST(SSKDFTest, HMACNegativeTests) {
  const uint8_t secret[16] = {0};
  std::vector<uint8_t> out(16);

  // NULL output
  ASSERT_FALSE(SSKDF_hmac(NULL, out.size(), EVP_sha256(), &secret[0],
                          sizeof(secret), NULL, 0, NULL, 0));

  // zero-length output
  ASSERT_FALSE(SSKDF_hmac(out.data(), 0, EVP_sha256(), &secret[0],
                          sizeof(secret), NULL, 0, NULL, 0));

  // NULL digest
  ASSERT_FALSE(SSKDF_hmac(out.data(), out.size(), NULL, &secret[0],
                          sizeof(secret), NULL, 0, NULL, 0));

  // NULL secret
  ASSERT_FALSE(SSKDF_hmac(out.data(), out.size(), EVP_sha256(), NULL, 0, NULL,
                          0, NULL, 0));

  // zero-length secret
  ASSERT_FALSE(SSKDF_hmac(out.data(), out.size(), EVP_sha256(), &secret[0], 0,
                          NULL, 0, NULL, 0));
}

TEST(KBKDFCounterTest, TestVectors) {
  FileTestGTest(
      "crypto/fipsmodule/kdf/test/kbkdf_counter.txt", [](FileTest *t) {
        const EVP_MD *md;
        std::string hash;
        ASSERT_TRUE(t->GetAttribute(&hash, "HASH"));
        if (hash == "SHA1") {
          md = EVP_sha1();
        } else if (hash == "SHA-224") {
          md = EVP_sha224();
        } else if (hash == "SHA-256") {
          md = EVP_sha256();
        } else if (hash == "SHA-384") {
          md = EVP_sha384();
        } else if (hash == "SHA-512") {
          md = EVP_sha512();
        } else {
          FAIL() << "Unknown HASH=" + hash;
        }

        std::vector<uint8_t> secret, info, expect;

        ASSERT_TRUE(t->GetBytes(&secret, "SECRET"));
        if (t->HasAttribute("INFO")) {
          ASSERT_TRUE(t->GetBytes(&info, "INFO"));
        } else {
          info = std::vector<uint8_t>(0);
        }
        ASSERT_TRUE(t->GetBytes(&expect, "EXPECT"));

        std::vector<uint8_t> out(expect.size());

        ASSERT_TRUE(KBKDF_ctr_hmac(out.data(), out.size(), md, secret.data(),
                                   secret.size(), info.data(), info.size()));
        ASSERT_EQ(Bytes(expect.data(), expect.size()),
                  Bytes(out.data(), out.size()));
      });
}

TEST(KBKDFCounterTest, NegativeTests) {
  const uint8_t secret[16] = {0};
  std::vector<uint8_t> out(16);

  // NULL output
  ASSERT_FALSE(KBKDF_ctr_hmac(NULL, out.size(), EVP_sha256(), &secret[0],
                              sizeof(secret), NULL, 0));

  // zero-length output
  ASSERT_FALSE(KBKDF_ctr_hmac(out.data(), 0, EVP_sha256(), &secret[0],
                              sizeof(secret), NULL, 0));

  // NULL Digest
  ASSERT_FALSE(KBKDF_ctr_hmac(out.data(), out.size(), NULL, &secret[0],
                              sizeof(secret), NULL, 0));

  // NULL secret
  ASSERT_FALSE(KBKDF_ctr_hmac(out.data(), out.size(), EVP_sha256(), NULL,
                              sizeof(secret), NULL, 0));

  // zero-length secret
  ASSERT_FALSE(KBKDF_ctr_hmac(out.data(), out.size(), EVP_sha256(), &secret[0],
                              0, NULL, 0));
}

TEST(SRTPKDFTest, TestVectors) {
  // The keys are in hexadecimal so that util/fipstools/break-kat.go finds only
  // the self-test's copy of the RFC 3711 key.
  static const struct {
    const char *key;
    const char *salt;
    uint8_t label;
    uint64_t index;
    uint32_t kdr;
    const char *expected;
  } kTests[] = {
      // RFC 3711, Appendix B.3.
      {"e1f97a0d3e018be0d64fa32c06de4139", "0ec675ad498afeebb6960b3aabe6",
       SRTPKDF_LABEL_SRTP_ENCRYPTION, 0, 0, "c61e7a93744f39ee10734afe3ff7a087"},
      {"e1f97a0d3e018be0d64fa32c06de4139", "0ec675ad498afeebb6960b3aabe6",
       SRTPKDF_LABEL_SRTP_SALT, 0, 0, "30cbbc08863d8c85d49db34a9ae1"},
      // A zero key derivation rate ignores the index.
      {"e1f97a0d3e018be0d64fa32c06de4139", "0ec675ad498afeebb6960b3aabe6",
       SRTPKDF_LABEL_SRTP_SALT, 0xffffffffffff, 0,
       "30cbbc08863d8c85d49db34a9ae1"},
      {"e1f97a0d3e018be0d64fa32c06de4139", "0ec675ad498afeebb6960b3aabe6",
       SRTPKDF_LABEL_SRTP_AUTHENTICATION, 0, 0,
       "cebe321f6ff7716b6fd4ab49af256a156d38baa48f0a0acf3c34e2359e6cdbce"
       "e049646c43d9327ad175578ef72270986371c10c9a369ac2f94a8c5fbcdddc25"
       "6d6e919a48b610ef17c2041e474035766b68642c59bbfc2f34db60dbdfb2"},
      // RFC 6188, Section 7.4.
      {"73edc66c4fa15776fb57f9505c17136550ffda71f3e8e5f1",
       "c8522f3acd4ce86d5add78edbb11", SRTPKDF_LABEL_SRTP_ENCRYPTION, 0, 0,
       "31874736a8f1143870c26e4857d8a5b2c4a354407faadabb"},
      // RFC 6188, Section 7.2.
      {"f0f04914b513f2763a1b1fa130f10e2998f6f6e43e4309d1e622a0e332b9f1b6",
       "3b04803de51ee7c96423ab5b78d2", SRTPKDF_LABEL_SRTP_ENCRYPTION, 0, 0,
       "5ba1064e30ec51613cad926c5a28ef731ec7fb397f70a960653caf06554cd8c4"},
      // NIST ACVP sample vectors for kdf-components, mode srtp, tcId 621.
      {"fc4dc412290891ba1ad24e2a5452910b46c43febcdf18715a6e5f0cb01f44055",
       "0b0dd1422552c32d6780741cd8b1", SRTPKDF_LABEL_SRTP_SALT,
       0xfe3d7735bb2d, 0x100, "f8fda1c3e199a243ade4976c6f02"},
      {"fc4dc412290891ba1ad24e2a5452910b46c43febcdf18715a6e5f0cb01f44055",
       "0b0dd1422552c32d6780741cd8b1", SRTPKDF_LABEL_SRTCP_SALT,
       0x7bcc711, 0x100, "859f979b6a600394be4504ff348d"},
  };

  for (const auto &test : kTests) {
    SCOPED_TRACE(test.expected);
    const std::vector<uint8_t> key = HexToBytes(test.key);
    const std::vector<uint8_t> salt = HexToBytes(test.salt);
    const std::vector<uint8_t> expected = HexToBytes(test.expected);
    std::vector<uint8_t> out(expected.size());
    ASSERT_TRUE(SRTPKDF(out.data(), out.size(), key.data(), key.size(),
                        salt.data(), salt.size(), test.label, test.index,
                        test.kdr));
    EXPECT_EQ(Bytes(expected), Bytes(out));
  }
}

TEST(SRTPKDFTest, NegativeTests) {
  const uint8_t key[32] = {0};
  const uint8_t salt[SRTPKDF_SALT_LEN] = {0};
  const size_t kMaxOutput = 1 << 20;
  std::vector<uint8_t> out(kMaxOutput + 1);

  // The largest valid inputs.
  EXPECT_TRUE(SRTPKDF(out.data(), kMaxOutput, key, sizeof(key), salt,
                      sizeof(salt), SRTPKDF_LABEL_SRTCP_SALT,
                      (UINT64_C(1) << 48) - 1, 1 << 24));

  // Invalid output.
  EXPECT_FALSE(SRTPKDF(nullptr, 16, key, 16, salt, sizeof(salt), 0, 0, 0));
  EXPECT_FALSE(SRTPKDF(out.data(), 0, key, 16, salt, sizeof(salt), 0, 0, 0));
  EXPECT_FALSE(SRTPKDF(out.data(), kMaxOutput + 1, key, 16, salt, sizeof(salt),
                       0, 0, 0));
  // Invalid master key.
  EXPECT_FALSE(SRTPKDF(out.data(), 16, nullptr, 16, salt, sizeof(salt), 0, 0,
                       0));
  EXPECT_FALSE(SRTPKDF(out.data(), 16, key, 17, salt, sizeof(salt), 0, 0, 0));
  // Invalid master salt, including an unpadded AES-GCM one.
  EXPECT_FALSE(SRTPKDF(out.data(), 16, key, 16, nullptr, sizeof(salt), 0, 0,
                       0));
  EXPECT_FALSE(SRTPKDF(out.data(), 16, key, 16, salt, 12, 0, 0, 0));
  // Invalid label.
  EXPECT_FALSE(SRTPKDF(out.data(), 16, key, 16, salt, sizeof(salt), 6, 0, 0));
  // Index longer than 48 bits.
  EXPECT_FALSE(SRTPKDF(out.data(), 16, key, 16, salt, sizeof(salt), 0,
                       UINT64_C(1) << 48, 0));
  // Key derivation rate that is not a power of two, or is over 2^24.
  EXPECT_FALSE(SRTPKDF(out.data(), 16, key, 16, salt, sizeof(salt), 0, 0, 3));
  EXPECT_FALSE(SRTPKDF(out.data(), 16, key, 16, salt, sizeof(salt), 0, 0,
                       1 << 25));
}
