// Copyright (C) 1995-1998 Eric Young (eay@cryptsoft.com) All rights reserved.
// SPDX-License-Identifier: Apache-2.0

#include <memory>
#include <string>
#include <vector>

#include <gtest/gtest.h>

#include <openssl/digest.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>

#include "../../../crypto/fipsmodule/hmac/internal.h"
#include "../test/file_test.h"
#include "../test/test_util.h"
#include "../test/wycheproof_util.h"


static const EVP_MD *GetDigest(const std::string &name) {
  if (name == "MD5") {
    return EVP_md5();
  } else if (name == "SHA1") {
    return EVP_sha1();
  } else if (name == "SHA224") {
    return EVP_sha224();
  } else if (name == "SHA256") {
    return EVP_sha256();
  } else if (name == "SHA384") {
    return EVP_sha384();
  } else if (name == "SHA512") {
    return EVP_sha512();
  } else if (name == "SHA512/224") {
    return EVP_sha512_224();
  } else if (name == "SHA512/256") {
    return EVP_sha512_256();
  } else if (name == "SHA3-224") {
    return EVP_sha3_224();
  } else if (name == "SHA3-256") {
    return EVP_sha3_256();
  } else if (name == "SHA3-384") {
    return EVP_sha3_384();
  } else if (name == "SHA3-512") {
    return EVP_sha3_512();
  }
  return nullptr;
}

static size_t GetPrecomputedKeySize(const std::string &name) {
  if (name == "MD5") {
    return HMAC_MD5_PRECOMPUTED_KEY_SIZE;
  } else if (name == "SHA1") {
    return HMAC_SHA1_PRECOMPUTED_KEY_SIZE;
  } else if (name == "SHA224") {
    return HMAC_SHA224_PRECOMPUTED_KEY_SIZE;
  } else if (name == "SHA256") {
    return HMAC_SHA256_PRECOMPUTED_KEY_SIZE;
  } else if (name == "SHA384") {
    return HMAC_SHA384_PRECOMPUTED_KEY_SIZE;
  } else if (name == "SHA512") {
    return HMAC_SHA512_PRECOMPUTED_KEY_SIZE;
  } else if (name == "SHA512/224") {
    return HMAC_SHA512_224_PRECOMPUTED_KEY_SIZE;
  } else if (name == "SHA512/256") {
    return HMAC_SHA512_256_PRECOMPUTED_KEY_SIZE;
  }
  return 0;
}

static void RunHMACTestEVP(const std::vector<uint8_t> &key,
                           const std::vector<uint8_t> &msg,
                           const std::vector<uint8_t> &tag, const EVP_MD *md) {

  bssl::UniquePtr<EVP_PKEY> pkey_mac(
      EVP_PKEY_new_mac_key(EVP_PKEY_HMAC, nullptr, key.data(), key.size()));
  ASSERT_TRUE(pkey_mac);

  bssl::UniquePtr<EVP_PKEY_CTX> ctx(EVP_PKEY_CTX_new_id(EVP_PKEY_HMAC, NULL));
  ASSERT_TRUE(ctx);
  ASSERT_TRUE(EVP_PKEY_keygen_init(ctx.get()));
  auto hexkey = EncodeHex(key);
  ASSERT_TRUE(EVP_PKEY_CTX_ctrl_str(ctx.get(), "hexkey", hexkey.data()));
  EVP_PKEY* my_pkey = NULL;
  ASSERT_TRUE(EVP_PKEY_keygen(ctx.get(), &my_pkey));
  bssl::UniquePtr<EVP_PKEY> pkey_gen(my_pkey);
  ASSERT_TRUE(pkey_gen);
  for (const auto pkey : {pkey_mac.get(), pkey_gen.get()}) {

    bssl::ScopedEVP_MD_CTX copy, mctx;
    size_t len;
    std::vector<uint8_t> actual;
    ASSERT_TRUE(EVP_DigestSignInit(mctx.get(), nullptr, md, nullptr, pkey));
    // Make a copy we can test against later.
    ASSERT_TRUE(EVP_MD_CTX_copy_ex(copy.get(), mctx.get()));
    ASSERT_TRUE(EVP_DigestSignUpdate(mctx.get(), msg.data(), msg.size()));
    ASSERT_TRUE(EVP_DigestSignFinal(mctx.get(), nullptr, &len));
    actual.resize(len);
    ASSERT_TRUE(EVP_DigestSignFinal(mctx.get(), actual.data(), &len));
    actual.resize(len);
    // Wycheproof tests truncate the tags down to |tagSize|. Expected outputs in
    // hmac_tests.txt have the length of the entire tag.
    EXPECT_EQ(Bytes(tag), Bytes(actual.data(), tag.size()));

    // Repeat the test with |copy|, to check |EVP_MD_CTX_copy_ex| duplicated
    // everything.
    len = 0;
    actual.clear();
    ASSERT_TRUE(EVP_DigestSignUpdate(copy.get(), msg.data(), msg.size()));
    ASSERT_TRUE(EVP_DigestSignFinal(copy.get(), nullptr, &len));
    actual.resize(len);
    ASSERT_TRUE(EVP_DigestSignFinal(copy.get(), actual.data(), &len));
    actual.resize(len);
    EXPECT_EQ(Bytes(tag), Bytes(actual.data(), tag.size()));

    // Test using the one-shot API.
    mctx.Reset();
    copy.Reset();
    len = 0;
    actual.clear();
    ASSERT_TRUE(EVP_DigestSignInit(mctx.get(), nullptr, md, nullptr, pkey));
    ASSERT_TRUE(EVP_MD_CTX_copy_ex(copy.get(), mctx.get()));
    ASSERT_TRUE(
        EVP_DigestSign(mctx.get(), nullptr, &len, msg.data(), msg.size()));
    actual.resize(len);
    ASSERT_TRUE(
        EVP_DigestSign(mctx.get(), actual.data(), &len, msg.data(), msg.size()));
    actual.resize(len);
    EXPECT_EQ(Bytes(tag), Bytes(actual.data(), tag.size()));

    // Repeat the test with |copy|, to check |EVP_MD_CTX_copy_ex| duplicated
    // everything.
    len = 0;
    actual.clear();
    ASSERT_TRUE(EVP_DigestSignUpdate(copy.get(), msg.data(), msg.size()));
    ASSERT_TRUE(EVP_DigestSignFinal(copy.get(), nullptr, &len));
    actual.resize(len);
    ASSERT_TRUE(EVP_DigestSignFinal(copy.get(), actual.data(), &len));
    actual.resize(len);
    EXPECT_EQ(Bytes(tag), Bytes(actual.data(), tag.size()));

    // Test feeding the input in byte by byte.
    mctx.Reset();
    ASSERT_TRUE(EVP_DigestSignInit(mctx.get(), nullptr, md, nullptr, pkey));
    for (const unsigned char &i : msg) {
      ASSERT_TRUE(EVP_DigestSignUpdate(mctx.get(), &i, 1));
    }
    ASSERT_TRUE(EVP_DigestSignFinal(mctx.get(), actual.data(), &len));
    EXPECT_EQ(Bytes(tag), Bytes(actual.data(), tag.size()));


    // Test |EVP_PKEY| key creation with |EVP_PKEY_new_raw_private_key|.
    bssl::UniquePtr<EVP_PKEY> raw_pkey(EVP_PKEY_new_raw_private_key(
        EVP_PKEY_HMAC, nullptr, key.data(), key.size()));
    mctx.Reset();
    len = 0;
    actual.clear();
    EXPECT_TRUE(
        EVP_DigestSignInit(mctx.get(), nullptr, md, nullptr, raw_pkey.get()));
    EXPECT_TRUE(EVP_DigestSignUpdate(mctx.get(), msg.data(), msg.size()));
    EXPECT_TRUE(EVP_DigestSignFinal(mctx.get(), nullptr, &len));
    actual.resize(len);
    EXPECT_TRUE(EVP_DigestSignFinal(mctx.get(), actual.data(), &len));
    actual.resize(len);
    EXPECT_EQ(Bytes(tag), Bytes(actual.data(), tag.size()));

    // Test retrieving key passed into |raw_pkey| with
    // |EVP_PKEY_get_raw_private_key|.
    std::vector<uint8_t> retrieved_key;
    size_t retrieved_key_len;
    EXPECT_TRUE(EVP_PKEY_get_raw_private_key(raw_pkey.get(), nullptr,
                                             &retrieved_key_len));
    EXPECT_EQ(key.size(), retrieved_key_len);
    retrieved_key.resize(retrieved_key_len);
    EXPECT_TRUE(EVP_PKEY_get_raw_private_key(raw_pkey.get(), retrieved_key.data(),
                                             &retrieved_key_len));
    retrieved_key.resize(retrieved_key_len);
    EXPECT_EQ(Bytes(retrieved_key), Bytes(key));

    // Test retrieving key with a buffer length that's too small. This should fail
    if (!key.empty()) {
      size_t short_key_len = retrieved_key_len - 1;
      EXPECT_FALSE(EVP_PKEY_get_raw_private_key(
          raw_pkey.get(), retrieved_key.data(), &short_key_len));
    }
  }
}


TEST(HMACTest, TestVectors) {
  FileTestGTest("crypto/hmac_extra/hmac_tests.txt", [](FileTest *t) {
    std::string digest_str;
    ASSERT_TRUE(t->GetAttribute(&digest_str, "HMAC"));
    const EVP_MD *digest = GetDigest(digest_str);
    ASSERT_TRUE(digest) << "Unknown digest: " << digest_str;

    std::vector<uint8_t> key, input, output;
    ASSERT_TRUE(t->GetBytes(&key, "Key"));
    ASSERT_TRUE(t->GetBytes(&input, "Input"));
    ASSERT_TRUE(t->GetBytes(&output, "Output"));
    ASSERT_EQ(EVP_MD_size(digest), output.size());

    // Test using the one-shot API.
    const unsigned expected_mac_len = EVP_MD_size(digest);
    std::unique_ptr<uint8_t[]> mac(new uint8_t[expected_mac_len]);
    unsigned mac_len;
    ASSERT_TRUE(HMAC(digest, key.data(), key.size(), input.data(), input.size(),
                     mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len); // Clear the prior correct answer

    // Test using HMAC_CTX.
    bssl::ScopedHMAC_CTX ctx;
    ASSERT_TRUE(
        HMAC_Init_ex(ctx.get(), key.data(), key.size(), digest, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len); // Clear the prior correct answer

    // Test that an HMAC_CTX may be reset with the same key.
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), nullptr, 0, digest, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len); // Clear the prior correct answer

    // Test that an HMAC_CTX may be reset with the same key and a null md
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), nullptr, 0, nullptr, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len);  // Clear the prior correct answer

    // Some callers will call init multiple times and we need to ensure that doesn't break anything
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), key.data(), key.size(), digest, nullptr));
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), nullptr, 0, nullptr, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len);  // Clear the prior correct answer

    // Test feeding the input in byte by byte.
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), nullptr, 0, nullptr, nullptr));
    for (size_t i = 0; i < input.size(); i++) {
      ASSERT_TRUE(HMAC_Update(ctx.get(), &input[i], 1));
    }
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));

    // Test consuming HMAC through the |EVP_PKEY_HMAC| interface.
    RunHMACTestEVP(key, input, output, digest);
  });
}

TEST(HMACTest, DigestSignInitClearsFinalisedFlag) {
  static const uint8_t kKey[20] = {
      0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b,
      0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b,
  };
  static const uint8_t kMessage[] = "HMACTest.DigestSignInitClearsFinalisedFlag";
  const std::vector<uint8_t> expected = HexToBytes(
      "a4de8c683e477ac59b68da894b7690f2"
      "0f9d505678df6d86ff62122935455f5c");

  bssl::ScopedEVP_MD_CTX ctx;
  uint8_t digest[EVP_MAX_MD_SIZE];
  unsigned digest_len = 0;
  ASSERT_TRUE(EVP_DigestInit_ex(ctx.get(), EVP_sha256(), nullptr));
  ASSERT_TRUE(
      EVP_DigestUpdate(ctx.get(), kMessage, sizeof(kMessage) - 1));
  ASSERT_TRUE(EVP_DigestFinal_ex(ctx.get(), digest, &digest_len));

  // A finalized plain-digest context rejects further updates.
  EXPECT_FALSE(EVP_DigestUpdate(ctx.get(), kMessage, sizeof(kMessage) - 1));
  EXPECT_EQ(ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED,
            ERR_GET_REASON(ERR_get_error()));

  // Reusing that context for HMAC must clear the finalized flag.
  bssl::UniquePtr<EVP_PKEY> pkey(EVP_PKEY_new_mac_key(
      EVP_PKEY_HMAC, nullptr, kKey, sizeof(kKey)));
  ASSERT_TRUE(pkey);
  ASSERT_TRUE(EVP_DigestSignInit(ctx.get(), nullptr, EVP_sha256(), nullptr,
                                 pkey.get()));
  ASSERT_TRUE(
      EVP_DigestSignUpdate(ctx.get(), kMessage, sizeof(kMessage) - 1));

  uint8_t hmac[EVP_MAX_MD_SIZE];
  size_t hmac_len = sizeof(hmac);
  ASSERT_TRUE(EVP_DigestSignFinal(ctx.get(), hmac, &hmac_len));
  EXPECT_EQ(Bytes(expected), Bytes(hmac, hmac_len));
}

TEST(HMACTest, DigestSignWithExternalPkeyCtx) {
  static const uint8_t kKey[] = "key";
  static const uint8_t kMessage[] =
      "HMACTest.DigestSignWithExternalPkeyCtx";
  const std::vector<uint8_t> expected = HexToBytes(
      "4d996478110718956bd3659a38e9a022"
      "a8eee1ab2dc6766cac28417f0a099a5e");

  bssl::UniquePtr<EVP_PKEY> pkey(EVP_PKEY_new_mac_key(
      EVP_PKEY_HMAC, nullptr, kKey, sizeof(kKey) - 1));
  ASSERT_TRUE(pkey);
  bssl::UniquePtr<EVP_PKEY_CTX> pctx(
      EVP_PKEY_CTX_new(pkey.get(), nullptr));
  ASSERT_TRUE(pctx);

  bssl::ScopedEVP_MD_CTX ctx;
  EVP_MD_CTX_set_pkey_ctx(ctx.get(), pctx.get());

  EVP_PKEY_CTX *returned_pctx = nullptr;
  ASSERT_TRUE(EVP_DigestSignInit(ctx.get(), &returned_pctx, EVP_sha256(),
                                 nullptr, pkey.get()));
  EXPECT_EQ(pctx.get(), returned_pctx);
  ASSERT_TRUE(
      EVP_DigestSignUpdate(ctx.get(), kMessage, sizeof(kMessage) - 1));

  uint8_t hmac[EVP_MAX_MD_SIZE];
  size_t hmac_len = sizeof(hmac);
  ASSERT_TRUE(EVP_DigestSignFinal(ctx.get(), hmac, &hmac_len));
  EXPECT_EQ(Bytes(expected), Bytes(hmac, hmac_len));
}

// |EVP_PKEY_HMAC| keeps its hash state in the key context, leaving |md_data|
// without a digest state for the plain digest finalizer to finish.
TEST(HMACTest, DigestFinalRejectsHMACSigningContext) {
  static const uint8_t kKey[] = "key";
  static const uint8_t kMessage[] =
      "HMACTest.DigestFinalRejectsHMACSigningContext";

  bssl::UniquePtr<EVP_PKEY> pkey(
      EVP_PKEY_new_mac_key(EVP_PKEY_HMAC, nullptr, kKey, sizeof(kKey) - 1));
  ASSERT_TRUE(pkey);

  for (const EVP_MD *md :
       {EVP_sha1(), EVP_sha256(), EVP_sha512(), EVP_sha3_256()}) {
    SCOPED_TRACE(EVP_MD_type(md));
    uint8_t expected[EVP_MAX_MD_SIZE];
    unsigned expected_len = 0;
    ASSERT_TRUE(HMAC(md, kKey, sizeof(kKey) - 1, kMessage, sizeof(kMessage) - 1,
                     expected, &expected_len));

    bssl::ScopedEVP_MD_CTX ctx;
    ASSERT_TRUE(
        EVP_DigestSignInit(ctx.get(), nullptr, md, nullptr, pkey.get()));
    ASSERT_TRUE(
        EVP_DigestSignUpdate(ctx.get(), kMessage, sizeof(kMessage) - 1));

    uint8_t digest[EVP_MAX_MD_SIZE];
    unsigned digest_len = 0;
    ERR_clear_error();
    EXPECT_FALSE(EVP_DigestFinal_ex(ctx.get(), digest, &digest_len));
    EXPECT_EQ(ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED,
              ERR_GET_REASON(ERR_get_error()));
    EXPECT_EQ(0u, digest_len);

    // The rejection must not disturb the HMAC operation.
    uint8_t hmac[EVP_MAX_MD_SIZE];
    size_t hmac_len = sizeof(hmac);
    ASSERT_TRUE(EVP_DigestSignFinal(ctx.get(), hmac, &hmac_len));
    EXPECT_EQ(Bytes(expected, expected_len), Bytes(hmac, hmac_len));
  }
}

TEST(HMACTest, TestVectorsPrecomputedKey) {
  FileTestGTest("crypto/hmac_extra/hmac_tests.txt", [](FileTest *t) {
    std::string digest_str;
    ASSERT_TRUE(t->GetAttribute(&digest_str, "HMAC"));
    const EVP_MD *digest = GetDigest(digest_str);
    ASSERT_TRUE(digest) << "Unknown digest: " << digest_str;

    std::vector<uint8_t> key, input, output;
    ASSERT_TRUE(t->GetBytes(&key, "Key"));
    ASSERT_TRUE(t->GetBytes(&input, "Input"));
    ASSERT_TRUE(t->GetBytes(&output, "Output"));
    ASSERT_EQ(EVP_MD_size(digest), output.size());

    // Test using the one-shot API.
    const unsigned expected_mac_len = EVP_MD_size(digest);
    std::unique_ptr<uint8_t[]> mac(new uint8_t[expected_mac_len]);
    unsigned mac_len;
    ASSERT_TRUE(HMAC(digest, key.data(), key.size(), input.data(), input.size(),
                     mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len); // Clear the prior correct answer

    // Digests that do not support pre-computed keys will have a non-positive
    // pre-computed key size. In this case, assert that we can't successfully
    // call precomputed-key functions.
    bssl::ScopedHMAC_CTX ctx;
    if (GetPrecomputedKeySize(digest_str) <= 0) {
        ASSERT_TRUE(
            HMAC_Init_ex(ctx.get(), key.data(), key.size(), digest, nullptr));
        ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
        ASSERT_FALSE(HMAC_set_precomputed_key_export(ctx.get()));
        size_t len;
        ASSERT_FALSE(HMAC_get_precomputed_key(ctx.get(), key.data(), &len));
        ASSERT_FALSE(HMAC_Init_from_precomputed_key(ctx.get(), key.data(), key.size(), digest));
        return;
    }

    // Test using the one-shot API with precompute
    ASSERT_TRUE(HMAC_with_precompute(digest, key.data(), key.size(),
                                     input.data(), input.size(), mac.get(),
                                     &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len); // Clear the prior correct answer

    // Test using HMAC_CTX.
    ASSERT_TRUE(
        HMAC_Init_ex(ctx.get(), key.data(), key.size(), digest, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len); // Clear the prior correct answer

    uint8_t precomputed_key[HMAC_MAX_PRECOMPUTED_KEY_SIZE];

    // Test that the precomputed key cannot be exported without calling
    // HMAC_set_precomputed_key_export
    size_t precomputed_key_len_out = HMAC_MAX_PRECOMPUTED_KEY_SIZE;
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), key.data(), key.size(), digest, nullptr));
    ASSERT_FALSE(HMAC_get_precomputed_key(ctx.get(), precomputed_key, &precomputed_key_len_out));

    // Test that the precomputed key cannot be exported if ctx not initialized
    // and the precomputed_key_export flag cannot be set
    bssl::ScopedHMAC_CTX ctx2;
    ASSERT_FALSE(HMAC_set_precomputed_key_export(ctx2.get()));
    precomputed_key_len_out = HMAC_MAX_PRECOMPUTED_KEY_SIZE;
    ASSERT_FALSE(HMAC_get_precomputed_key(ctx2.get(), precomputed_key, &precomputed_key_len_out));

    // Get the precomputed key length for later use
    // And test the precomputed key size is at most HMAC_MAX_PRECOMPUTED_KEY_SIZE
    // and is equal to HMAC_xxx_PRECOMPUTED_KEY_SIZE, where xxx is the digest name
    ASSERT_TRUE(HMAC_set_precomputed_key_export(ctx.get()));
    size_t precomputed_key_len;
    HMAC_get_precomputed_key(ctx.get(), nullptr, &precomputed_key_len);
    ASSERT_LE(precomputed_key_len, (size_t) HMAC_MAX_PRECOMPUTED_KEY_SIZE);
    ASSERT_EQ(GetPrecomputedKeySize(digest_str), precomputed_key_len);

    // Test that at this point, the context cannot be used with HMAC_Update
    ASSERT_FALSE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_FALSE(HMAC_Final(ctx.get(), mac.get(), &mac_len));

    // Export the precomputed key for later use
    precomputed_key_len_out = HMAC_MAX_PRECOMPUTED_KEY_SIZE;
    ASSERT_TRUE(HMAC_get_precomputed_key(ctx.get(), precomputed_key, &precomputed_key_len_out));
    ASSERT_EQ(precomputed_key_len, precomputed_key_len_out);

    // Test that at this point, the context can be used with HMAC_Update
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len); // Clear the prior correct answer

    // Test that an HMAC_CTX may be reset with the same key but with HMAC_Init_from_precomputed_key
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), nullptr, 0, digest));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len); // Clear the prior correct answer

    // Test that an HMAC_CTX may be reset with the same key and a null md but using the Init_from_precomputed_key instead
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), nullptr, 0, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len);  // Clear the prior correct answer

    // Some callers will call init multiple times and we need to ensure that doesn't break anything but using a mix of Init_ex and Init_from_precomputed_key
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), key.data(), key.size(), digest, nullptr));
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), nullptr, 0, nullptr));
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), nullptr, 0, nullptr, nullptr));
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), nullptr, 0, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len);  // Clear the prior correct answer

    // Test that the HMAC_CTX can be reset using the precomputed key
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), precomputed_key, precomputed_key_len, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len);  // Clear the prior correct answer

    // Same test but starting from an empty context
    ctx.Reset();
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), precomputed_key, precomputed_key_len, digest));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len);  // Clear the prior correct answer

    // Some callers will call init_from_precomputed_key multiple times and we need to ensure that doesn't break anything
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), precomputed_key, precomputed_key_len, nullptr));
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), nullptr, 0, nullptr));
    ASSERT_TRUE(HMAC_Update(ctx.get(), input.data(), input.size()));
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));
    OPENSSL_memset(mac.get(), 0, expected_mac_len);  // Clear the prior correct answer

    // Test that we get an error if the out_len is not large enough or is null
    uint8_t precomputed_key2[HMAC_MAX_PRECOMPUTED_KEY_SIZE];
    size_t precomputed_key_len_out2;
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), key.data(), key.size(), digest, nullptr));
    ASSERT_TRUE(HMAC_set_precomputed_key_export(ctx.get()));
    ASSERT_TRUE(HMAC_set_precomputed_key_export(ctx.get())); // testing we can set it twice
    precomputed_key_len_out2 = precomputed_key_len - 1; // slightly too short
    ASSERT_FALSE(HMAC_get_precomputed_key(ctx.get(), precomputed_key2, &precomputed_key_len_out2));
    precomputed_key_len_out2 = 0; // 0-size should also fail
    ASSERT_FALSE(HMAC_get_precomputed_key(ctx.get(), precomputed_key2, &precomputed_key_len_out2));
    ASSERT_FALSE(HMAC_get_precomputed_key(ctx.get(), precomputed_key2, nullptr));

    // Test that we get the same precompute_key the second time we correctly call HMAC_get_precomputed_key
    precomputed_key_len_out2 = precomputed_key_len; // testing with the out_len is the exact value
    ASSERT_TRUE(HMAC_get_precomputed_key(ctx.get(), precomputed_key2, &precomputed_key_len_out2));
    ASSERT_EQ(precomputed_key_len, precomputed_key_len_out2);
    ASSERT_EQ(Bytes(precomputed_key, precomputed_key_len), Bytes(precomputed_key2, precomputed_key_len));
    OPENSSL_memset(precomputed_key2, 0, HMAC_MAX_PRECOMPUTED_KEY_SIZE);  // Clear the prior correct answer

    // Test that at this point, the context cannot be used to re-export the precomputed key
    precomputed_key_len_out2 = HMAC_MAX_PRECOMPUTED_KEY_SIZE;
    ASSERT_FALSE(HMAC_get_precomputed_key(ctx.get(), precomputed_key2, &precomputed_key_len_out2));
    // Check that precomputed_key_len_out2 and precomputed_key2 were not modified and are still their original value
    uint8_t zero_precomputed_key[HMAC_MAX_PRECOMPUTED_KEY_SIZE];
    OPENSSL_memset(zero_precomputed_key, 0, HMAC_MAX_PRECOMPUTED_KEY_SIZE);
    ASSERT_EQ((size_t)HMAC_MAX_PRECOMPUTED_KEY_SIZE, precomputed_key_len_out2);
    ASSERT_EQ(Bytes(zero_precomputed_key, HMAC_MAX_PRECOMPUTED_KEY_SIZE), Bytes(precomputed_key2, HMAC_MAX_PRECOMPUTED_KEY_SIZE));

    // Same but initializing the ctx using the precompute key in the first place
    ctx.Reset();
    ASSERT_TRUE(HMAC_Init_from_precomputed_key(ctx.get(), precomputed_key, precomputed_key_len, digest));
    ASSERT_TRUE(HMAC_set_precomputed_key_export(ctx.get()));
    ASSERT_TRUE(HMAC_get_precomputed_key(ctx.get(), precomputed_key2, &precomputed_key_len_out2));
    ASSERT_EQ(precomputed_key_len, precomputed_key_len_out2);
    ASSERT_EQ(Bytes(precomputed_key, precomputed_key_len), Bytes(precomputed_key2, precomputed_key_len));

    // Test feeding the input in byte by byte after initializing from precomputed key
    ASSERT_TRUE(HMAC_Init_ex(ctx.get(), nullptr, 0, nullptr, nullptr));
    for (size_t i = 0; i < input.size(); i++) {
      ASSERT_TRUE(HMAC_Update(ctx.get(), &input[i], 1));
    }
    ASSERT_TRUE(HMAC_Final(ctx.get(), mac.get(), &mac_len));
    EXPECT_EQ(Bytes(output), Bytes(mac.get(), mac_len));

    // Test consuming HMAC through the |EVP_PKEY_HMAC| interface.
    RunHMACTestEVP(key, input, output, digest);

    // Test that initializing without the precomputed_key does not work
    ctx.Reset();
    ASSERT_FALSE(HMAC_Init_from_precomputed_key(ctx.get(), nullptr, precomputed_key_len, digest));

    // Test that initializing with the wrong precomputed_key_len does not work
    ctx.Reset();
    ASSERT_FALSE(HMAC_Init_from_precomputed_key(ctx.get(), nullptr, 1, digest));
    ASSERT_FALSE(HMAC_Init_from_precomputed_key(ctx.get(), nullptr, precomputed_key_len+1, digest));
  });
}

static void RunWycheproofTest(const char *path, const EVP_MD *md) {
  SCOPED_TRACE(path);
  FileTestGTest(path, [&](FileTest *t) {
    t->IgnoreInstruction("keySize");
    t->IgnoreInstruction("tagSize");
    std::vector<uint8_t> key, msg, tag;
    ASSERT_TRUE(t->GetBytes(&key, "key"));
    ASSERT_TRUE(t->GetBytes(&msg, "msg"));
    ASSERT_TRUE(t->GetBytes(&tag, "tag"));
    WycheproofResult result;
    ASSERT_TRUE(GetWycheproofResult(t, &result));

    if (!result.IsValid()) {
      // Wycheproof tests assume the HMAC implementation checks the MAC. Ours
      // simply computes the HMAC, so skip the tests with invalid outputs.
      return;
    }

    uint8_t out[EVP_MAX_MD_SIZE];
    unsigned out_len;
    ASSERT_TRUE(HMAC(md, key.data(), key.size(), msg.data(), msg.size(), out,
                     &out_len));
    // Wycheproof tests truncate the tags down to |tagSize|.
    ASSERT_LE(tag.size(), out_len);
    EXPECT_EQ(Bytes(out, tag.size()), Bytes(tag));

    // Run Wycheproof tests through the |EVP_PKEY_HMAC| interface.
    RunHMACTestEVP(key, msg, tag, md);
  });
}

TEST(HMACTest, WycheproofSHA1) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha1_test.txt",
                    EVP_sha1());
}

TEST(HMACTest, WycheproofSHA224) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha224_test.txt",
                    EVP_sha224());
}

TEST(HMACTest, WycheproofSHA256) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha256_test.txt",
                    EVP_sha256());
}

TEST(HMACTest, WycheproofSHA384) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha384_test.txt",
                    EVP_sha384());
}

TEST(HMACTest, WycheproofSHA512) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha512_test.txt",
                    EVP_sha512());
}

TEST(HMACTest, WycheproofSHA512_224) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha512_224_test.txt",
                    EVP_sha512_224());
}

TEST(HMACTest, WycheproofSHA512_256) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha512_256_test.txt",
                    EVP_sha512_256());
}

TEST(HMACTest, WycheproofSHA3_224) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha3_224_test.txt",
                    EVP_sha3_224());
}

TEST(HMACTest, WycheproofSHA3_256) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha3_256_test.txt",
                    EVP_sha3_256());
}

TEST(HMACTest, WycheproofSHA3_384) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha3_384_test.txt",
                    EVP_sha3_384());
}

TEST(HMACTest, WycheproofSHA3_512) {
  RunWycheproofTest("third_party/wycheproof_testvectors/hmac_sha3_512_test.txt",
                    EVP_sha3_512());
}

TEST(HMACTest, EVP_DigestVerify) {
  bssl::UniquePtr<EVP_PKEY> pkey(
      EVP_PKEY_new_mac_key(EVP_PKEY_HMAC, nullptr, nullptr, 0));
  ASSERT_TRUE(pkey);

  bssl::ScopedEVP_MD_CTX mctx;
  EXPECT_FALSE(EVP_DigestVerifyInit(mctx.get(), nullptr, EVP_sha256(), nullptr,
                                    pkey.get()));
  EXPECT_EQ(EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE,
            ERR_GET_REASON(ERR_get_error()));

  EXPECT_FALSE(EVP_DigestVerifyUpdate(mctx.get(), nullptr, 0));
  EXPECT_EQ(EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE,
            ERR_GET_REASON(ERR_get_error()));

  EXPECT_FALSE(EVP_DigestVerifyFinal(mctx.get(), nullptr, 0));
  EXPECT_EQ(EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE,
            ERR_GET_REASON(ERR_get_error()));

  EXPECT_FALSE(EVP_DigestVerify(mctx.get(), nullptr, 0, nullptr, 0));
  EXPECT_EQ(EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE,
            ERR_GET_REASON(ERR_get_error()));
}

TEST(HMACTest, HandlesNullOutputParameters) {
  bssl::ScopedHMAC_CTX ctx;
  const EVP_MD *digest = EVP_sha256();
  // make key and input valid
  const uint8_t key[32] = {0};
  const uint8_t input[16] = {0};
  
  // Test one-shot API with out and out_len as NULL
  ASSERT_FALSE(HMAC(digest, &key[0], sizeof(key), &input[0], sizeof(input),
                  nullptr,nullptr));
  unsigned mac_len;
  // Test one-shot API with only out as NULL
  ASSERT_FALSE(HMAC(digest, &key[0], sizeof(key), &input[0], sizeof(input),
                  nullptr, &mac_len));

  // Test HMAC_ctx
  ASSERT_TRUE(HMAC_Init_ex(ctx.get(), &key[0], sizeof(key), digest, nullptr));
  ASSERT_TRUE(HMAC_Update(ctx.get(), &input[0], sizeof(input)));
  ASSERT_FALSE(HMAC_Final(ctx.get(), nullptr, nullptr));

  ASSERT_TRUE(HMAC_Init_ex(ctx.get(), &key[0], sizeof(key), digest, nullptr));
  ASSERT_TRUE(HMAC_Update(ctx.get(), &input[0], sizeof(input)));
  ASSERT_FALSE(HMAC_Final(ctx.get(), nullptr, &mac_len));
}

TEST(HMACTest, InitExResetsContext) {
  bssl::ScopedHMAC_CTX ctx;
  bssl::ScopedHMAC_CTX ctx_copy;

  const EVP_MD *digest = EVP_sha256();

  const uint8_t key1[] = "test_key_1";
  const uint8_t data1[] = "first_message";

  uint8_t mac1[EVP_MAX_MD_SIZE];
  uint8_t mac2[EVP_MAX_MD_SIZE];
  uint8_t mac3[EVP_MAX_MD_SIZE];
  unsigned mac_len;

  // First HMAC computation with |key1| and |data1|.
  ASSERT_TRUE(HMAC_Init_ex(ctx.get(), key1, sizeof(key1), digest, nullptr));
  ASSERT_TRUE(HMAC_Update(ctx.get(), data1, sizeof(data1)));
  // Copy to |ctx_copy| and finalize that to preserve |HMAC_STATE_IN_PROGRESS|
  // in |ctx|.
  ASSERT_TRUE(HMAC_CTX_copy(ctx_copy.get(), ctx.get()));
  ASSERT_TRUE(HMAC_Final(ctx_copy.get(), mac1, &mac_len));

  // Reset context with NULL |key|/|digest| - should reuse previous key and
  // reset state. This tests that |HMAC_Init_ex| properly resets even after
  // Update/Final.
  ASSERT_TRUE(HMAC_Init_ex(ctx.get(), nullptr, 0, nullptr, nullptr));
  ASSERT_TRUE(HMAC_Update(ctx.get(), data1, sizeof(data1)));
  ASSERT_TRUE(HMAC_Final(ctx.get(), mac2, &mac_len));

  // |mac1| and |mac2| should be the same (same key reused, context reset).
  EXPECT_EQ(Bytes(mac1, mac_len), Bytes(mac2, mac_len));

  // Reset |ctx| with NULL |key| but explicit digest - should reuse previous
  // key and reset state.
  ASSERT_TRUE(HMAC_Init_ex(ctx.get(), nullptr, 0, digest, nullptr));
  ASSERT_TRUE(HMAC_Update(ctx.get(), data1, sizeof(data1)));
  // Copy to |ctx_copy| and finalize that to preserve |HMAC_STATE_IN_PROGRESS|
  // in |ctx|.
  ASSERT_TRUE(HMAC_CTX_copy(ctx_copy.get(), ctx.get()));
  ASSERT_TRUE(HMAC_Final(ctx_copy.get(), mac3, &mac_len));

  // |mac1| and |mac3| should be the same (same key reused, context reset).
  EXPECT_EQ(Bytes(mac1, mac_len), Bytes(mac3, mac_len));
}

TEST(HMACTest, InitExRetryAfterUnsupportedDigest) {
  // The SHA-256 key, message and expected HMAC are also in hmac_tests.txt.
  uint8_t key[32];
  for (size_t i = 0; i < sizeof(key); i++) {
    key[i] = static_cast<uint8_t>(i);
  }
  static const uint8_t kMessage[] = "Sample message for keylen<blocklen";
  static const uint8_t kExpected[] = {
      0xa2, 0x8c, 0xf4, 0x31, 0x30, 0xee, 0x69, 0x6a,
      0x98, 0xf1, 0x4a, 0x37, 0x67, 0x8b, 0x56, 0xbc,
      0xfc, 0xbd, 0xd9, 0xe5, 0xcf, 0x69, 0x71, 0x7f,
      0xec, 0xf5, 0x48, 0x0f, 0x0e, 0xbd, 0xf7, 0x90,
  };
  static const uint8_t kOldKey[] = "old key";
  static const uint8_t kOldMessage[] = "discard this message";
  const EVP_MD *const retry_digests[] = {EVP_sha256(), nullptr};

  for (bool finalize_first : {false, true}) {
    SCOPED_TRACE(finalize_first);
    for (const EVP_MD *retry_md : retry_digests) {
      SCOPED_TRACE(retry_md == nullptr);
      bssl::ScopedHMAC_CTX ctx;
      uint8_t mac[EVP_MAX_MD_SIZE];
      unsigned mac_len = 0;
      ASSERT_TRUE(HMAC_Init_ex(ctx.get(), kOldKey, sizeof(kOldKey) - 1,
                               EVP_sha256(), nullptr));
      ASSERT_TRUE(HMAC_Update(ctx.get(), kOldMessage, sizeof(kOldMessage) - 1));
      if (finalize_first) {
        ASSERT_TRUE(HMAC_Final(ctx.get(), mac, &mac_len));
      }

      // MD5-SHA1 is a valid digest, but is unsupported by HMAC. Its failure
      // must not prevent a valid rekey using the previous digest, including
      // the documented nullptr form for reusing that digest.
      ERR_clear_error();
      ASSERT_FALSE(HMAC_Init_ex(ctx.get(), key, sizeof(key), EVP_md5_sha1(),
                                nullptr));
      EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_HMAC,
                              HMAC_R_UNSUPPORTED_DIGEST));
      EXPECT_EQ(EVP_sha256(), HMAC_CTX_get_md(ctx.get()));
      if (finalize_first) {
        // The rejected call must not count as the initialization that a
        // finalized context requires before further use.
        EXPECT_FALSE(
            HMAC_Update(ctx.get(), kOldMessage, sizeof(kOldMessage) - 1));
      }
      ASSERT_TRUE(HMAC_Init_ex(ctx.get(), key, sizeof(key), retry_md, nullptr));
      ASSERT_TRUE(HMAC_Update(ctx.get(), kMessage, sizeof(kMessage) - 1));
      ASSERT_TRUE(HMAC_Final(ctx.get(), mac, &mac_len));
      ASSERT_EQ(sizeof(kExpected), mac_len);
      EXPECT_EQ(Bytes(kExpected), Bytes(mac, mac_len));
    }
  }
}

TEST(HMACTest, InitFromPrecomputedKeyRetryAfterRejection) {
  // The SHA-256 key, message and expected HMAC are also in hmac_tests.txt.
  uint8_t key[32];
  for (size_t i = 0; i < sizeof(key); i++) {
    key[i] = static_cast<uint8_t>(i);
  }
  static const uint8_t kMessage[] = "Sample message for keylen<blocklen";
  static const uint8_t kExpected[] = {
      0xa2, 0x8c, 0xf4, 0x31, 0x30, 0xee, 0x69, 0x6a,
      0x98, 0xf1, 0x4a, 0x37, 0x67, 0x8b, 0x56, 0xbc,
      0xfc, 0xbd, 0xd9, 0xe5, 0xcf, 0x69, 0x71, 0x7f,
      0xec, 0xf5, 0x48, 0x0f, 0x0e, 0xbd, 0xf7, 0x90,
  };
  static const uint8_t kOldKey[] = "old key";
  static const uint8_t kOldMessage[] = "discard this message";

  uint8_t precomputed_key[HMAC_MAX_PRECOMPUTED_KEY_SIZE];
  size_t precomputed_key_len = sizeof(precomputed_key);
  {
    bssl::ScopedHMAC_CTX export_ctx;
    ASSERT_TRUE(HMAC_Init_ex(export_ctx.get(), key, sizeof(key), EVP_sha256(),
                             nullptr));
    ASSERT_TRUE(HMAC_set_precomputed_key_export(export_ctx.get()));
    ASSERT_TRUE(HMAC_get_precomputed_key(export_ctx.get(), precomputed_key,
                                         &precomputed_key_len));
    ASSERT_EQ(size_t{HMAC_SHA256_PRECOMPUTED_KEY_SIZE}, precomputed_key_len);
  }

  // Each of these calls must fail without changing the context. The last
  // three use digests that HMAC supports, so they fail only after the digest
  // has been looked up.
  struct Rejection {
    const char *name;
    const EVP_MD *md;
    const uint8_t *precomputed_key;
    size_t precomputed_key_len;
    int expected_reason;  // Zero to skip checking the error.
  };
  const Rejection kRejections[] = {
      // MD5-SHA1 is a valid digest, but is unsupported by HMAC.
      {"unsupported digest", EVP_md5_sha1(), precomputed_key,
       precomputed_key_len, HMAC_R_UNSUPPORTED_DIGEST},
      // HMAC supports SHA3-256, but not with precomputed keys.
      {"no precomputed keys", EVP_sha3_256(), precomputed_key,
       precomputed_key_len, HMAC_R_PRECOMPUTED_KEY_NOT_SUPPORTED_FOR_DIGEST},
      // A SHA-256 precomputed key is too short for SHA-384.
      {"wrong length", EVP_sha384(), precomputed_key, precomputed_key_len, 0},
      {"missing key", EVP_sha384(), nullptr, HMAC_SHA384_PRECOMPUTED_KEY_SIZE,
       HMAC_R_MISSING_PARAMETERS},
  };
  const EVP_MD *const retry_digests[] = {EVP_sha256(), nullptr};

  for (const Rejection &rejection : kRejections) {
    SCOPED_TRACE(rejection.name);
    for (bool finalize_first : {false, true}) {
      SCOPED_TRACE(finalize_first);
      for (const EVP_MD *retry_md : retry_digests) {
        SCOPED_TRACE(retry_md == nullptr);
        bssl::ScopedHMAC_CTX ctx;
        uint8_t mac[EVP_MAX_MD_SIZE];
        unsigned mac_len = 0;
        ASSERT_TRUE(HMAC_Init_ex(ctx.get(), kOldKey, sizeof(kOldKey) - 1,
                                 EVP_sha256(), nullptr));
        ASSERT_TRUE(
            HMAC_Update(ctx.get(), kOldMessage, sizeof(kOldMessage) - 1));
        if (finalize_first) {
          ASSERT_TRUE(HMAC_Final(ctx.get(), mac, &mac_len));
        }

        ERR_clear_error();
        ASSERT_FALSE(HMAC_Init_from_precomputed_key(
            ctx.get(), rejection.precomputed_key, rejection.precomputed_key_len,
            rejection.md));
        if (rejection.expected_reason != 0) {
          EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_HMAC,
                                  rejection.expected_reason));
        }
        // The context must keep the previous digest, rather than pair the
        // rejected digest's methods with the previous digest's key state.
        EXPECT_EQ(EVP_sha256(), HMAC_CTX_get_md(ctx.get()));
        if (finalize_first) {
          // The rejected call must not count as the initialization that a
          // finalized context requires before further use.
          EXPECT_FALSE(
              HMAC_Update(ctx.get(), kOldMessage, sizeof(kOldMessage) - 1));
        }

        ASSERT_TRUE(HMAC_Init_from_precomputed_key(
            ctx.get(), precomputed_key, precomputed_key_len, retry_md));
        ASSERT_TRUE(HMAC_Update(ctx.get(), kMessage, sizeof(kMessage) - 1));
        ASSERT_TRUE(HMAC_Final(ctx.get(), mac, &mac_len));
        ASSERT_EQ(sizeof(kExpected), mac_len);
        EXPECT_EQ(Bytes(kExpected), Bytes(mac, mac_len));
      }
    }
  }
}
