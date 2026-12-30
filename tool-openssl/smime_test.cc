// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <algorithm>
#include <climits>
#include <cstdio>
#include <iterator>
#include <string>
#include <vector>

#include <gtest/gtest.h>
#include <openssl/bio.h>
#include <openssl/bytestring.h>
#include <openssl/obj.h>
#include <openssl/pem.h>
#include <openssl/pkcs7.h>

#include "internal.h"
#include "test_util.h"

static void ExpectEnvelopedDataCipher(const std::string &der, int cipher_nid) {
  CBS input, content_info, content_type, wrapped, enveloped, recipients,
      encrypted_content_info, data_type, algorithm, cipher;
  CBS_init(&input, reinterpret_cast<const uint8_t *>(der.data()), der.size());
  uint64_t version;
  ASSERT_TRUE(CBS_get_asn1(&input, &content_info, CBS_ASN1_SEQUENCE));
  ASSERT_TRUE(CBS_get_asn1(&content_info, &content_type, CBS_ASN1_OBJECT));
  EXPECT_EQ(NID_pkcs7_enveloped, OBJ_cbs2nid(&content_type));
  ASSERT_TRUE(CBS_get_asn1(
      &content_info, &wrapped,
      CBS_ASN1_CONTEXT_SPECIFIC | CBS_ASN1_CONSTRUCTED | 0));
  ASSERT_TRUE(CBS_get_asn1(&wrapped, &enveloped, CBS_ASN1_SEQUENCE));
  ASSERT_TRUE(CBS_get_asn1_uint64(&enveloped, &version));
  EXPECT_EQ(0u, version);
  ASSERT_TRUE(CBS_get_asn1(&enveloped, &recipients, CBS_ASN1_SET));
  ASSERT_TRUE(CBS_get_asn1(&enveloped, &encrypted_content_info,
                           CBS_ASN1_SEQUENCE));
  ASSERT_TRUE(
      CBS_get_asn1(&encrypted_content_info, &data_type, CBS_ASN1_OBJECT));
  EXPECT_EQ(NID_pkcs7_data, OBJ_cbs2nid(&data_type));
  ASSERT_TRUE(
      CBS_get_asn1(&encrypted_content_info, &algorithm, CBS_ASN1_SEQUENCE));
  ASSERT_TRUE(CBS_get_asn1(&algorithm, &cipher, CBS_ASN1_OBJECT));
  EXPECT_EQ(cipher_nid, OBJ_cbs2nid(&cipher));
}

class SmimeTempFileTest : public ::testing::Test {
 protected:
  ~SmimeTempFileTest() override {
    for (char *path : paths_) {
      delete[] path;
    }
  }

  void TearDown() override {
    for (const char *path : paths_) {
      RemoveFile(path);
    }
  }

  char *CreateTempPath() {
    char *path = new char[PATH_MAX];
    EXPECT_GT(createTempFILEpath(path), 0u);
    paths_.push_back(path);
    return path;
  }

 private:
  std::vector<char *> paths_;
};

TEST(SmimeTest, Help) {
  EXPECT_EQ(kToolExitSuccess, smimeTool({"-help"}));
}

TEST(SmimeTest, RejectsUnsupportedForm) {
  EXPECT_EQ(kToolExitFailure, smimeTool({"-sign"}));
}

TEST(SmimeTest, RequiresExactForm) {
  const args_list_t valid = {"-encrypt", "-binary", "-aes256", "-outform",
                             "DER",      "-in",     "in",      "-out",
                             "out",      "cert"};
  const std::vector<std::pair<std::string, bool>> required = {
      {"-encrypt", false}, {"-binary", false}, {"-aes256", false},
      {"-outform", true},  {"-in", true},       {"-out", true},
  };

  for (const auto &option : required) {
    args_list_t args = valid;
    auto it = std::find(args.begin(), args.end(), option.first);
    ASSERT_NE(args.end(), it);
    args.erase(it, it + (option.second ? 2 : 1));
    EXPECT_EQ(kToolExitFailure, smimeTool(args));

    args = valid;
    auto pos = args.insert(args.end() - 1, option.first);
    if (option.second) {
      auto original = std::find(valid.begin(), valid.end(), option.first);
      args.insert(pos + 1, *(original + 1));
    }
    EXPECT_EQ(kToolExitFailure, smimeTool(args));
  }

  args_list_t args = valid;
  args.pop_back();
  EXPECT_EQ(kToolExitFailure, smimeTool(args));

  args = valid;
  args.push_back("cert2");
  EXPECT_EQ(kToolExitFailure, smimeTool(args));

  args = valid;
  *std::next(std::find(args.begin(), args.end(), "-in")) = "";
  EXPECT_EQ(kToolExitFailure, smimeTool(args));

  args = valid;
  *std::next(std::find(args.begin(), args.end(), "-out")) = "";
  EXPECT_EQ(kToolExitFailure, smimeTool(args));

  args = valid;
  *std::next(std::find(args.begin(), args.end(), "-outform")) = "PEM";
  EXPECT_EQ(kToolExitFailure, smimeTool(args));
}

TEST_F(SmimeTempFileTest, EncryptAes256Der) {
  char *cert_path = CreateTempPath();
  char *key_path = CreateTempPath();
  char *in_path = CreateTempPath();
  char *out_path = CreateTempPath();

  bssl::UniquePtr<X509> cert;
  bssl::UniquePtr<EVP_PKEY> key;
  CreateAndSignX509Certificate(cert, &key);
  ASSERT_TRUE(cert);
  ASSERT_TRUE(key);

  bssl::UniquePtr<BIO> cert_out(BIO_new_file(cert_path, "w"));
  bssl::UniquePtr<BIO> key_out(BIO_new_file(key_path, "w"));
  ASSERT_TRUE(cert_out);
  ASSERT_TRUE(key_out);
  ASSERT_TRUE(PEM_write_bio_X509(cert_out.get(), cert.get()));
  ASSERT_TRUE(PEM_write_bio_PrivateKey(key_out.get(), key.get(), nullptr, nullptr,
                                       0, nullptr, nullptr));
  cert_out.reset();
  key_out.reset();

  static const char kPlaintext[] = "test payload\n";
  FILE *in_file = fopen(in_path, "wb");
  ASSERT_TRUE(in_file);
  ASSERT_EQ(sizeof(kPlaintext) - 1,
            fwrite(kPlaintext, 1, sizeof(kPlaintext) - 1, in_file));
  ASSERT_EQ(0, fclose(in_file));

  EXPECT_EQ(kToolExitSuccess,
            smimeTool({"-encrypt", "-binary", "-aes256", "-outform", "DER",
                       "-in", in_path, "-out", out_path, cert_path}));

  ExpectEnvelopedDataCipher(ReadFileToString(out_path), NID_aes_256_cbc);

  bssl::UniquePtr<BIO> encrypted(BIO_new_file(out_path, "rb"));
  ASSERT_TRUE(encrypted);
  bssl::UniquePtr<PKCS7> p7(d2i_PKCS7_bio(encrypted.get(), nullptr));
  ASSERT_TRUE(p7);
  ASSERT_TRUE(PKCS7_type_is_enveloped(p7.get()));

  bssl::UniquePtr<BIO> decrypted(BIO_new(BIO_s_mem()));
  ASSERT_TRUE(decrypted);
  OPENSSL_BEGIN_ALLOW_DEPRECATED
  ASSERT_TRUE(PKCS7_decrypt(p7.get(), key.get(), cert.get(), decrypted.get(), 0));
  OPENSSL_END_ALLOW_DEPRECATED
  const uint8_t *data;
  size_t len;
  ASSERT_TRUE(BIO_mem_contents(decrypted.get(), &data, &len));
  EXPECT_EQ(std::string(kPlaintext),
            std::string(reinterpret_cast<const char *>(data), len));
}

TEST_F(SmimeTempFileTest, InputFailurePreservesOutput) {
  char *cert_path = CreateTempPath();
  char *missing_path = CreateTempPath();
  char *out_path = CreateTempPath();
  RemoveFile(missing_path);

  bssl::UniquePtr<X509> cert;
  CreateAndSignX509Certificate(cert, nullptr);
  ASSERT_TRUE(cert);
  bssl::UniquePtr<BIO> cert_out(BIO_new_file(cert_path, "w"));
  ASSERT_TRUE(cert_out);
  ASSERT_TRUE(PEM_write_bio_X509(cert_out.get(), cert.get()));
  cert_out.reset();

  static const uint8_t kExisting[] = "keep";
  ASSERT_TRUE(WriteToFile(out_path, kExisting, sizeof(kExisting) - 1));
  EXPECT_EQ(kToolExitFailure,
            smimeTool({"-encrypt", "-binary", "-aes256", "-outform", "DER",
                       "-in", missing_path, "-out", out_path, cert_path}));
  EXPECT_EQ("keep", ReadFileToString(out_path));
}

TEST_F(SmimeTempFileTest, RejectsNonRsaRecipient) {
  char *cert_path = CreateTempPath();
  char *in_path = CreateTempPath();
  char *out_path = CreateTempPath();

  bssl::UniquePtr<X509> cert;
  CreateAndSignX509Certificate(cert, nullptr, EVP_PKEY_EC);
  ASSERT_TRUE(cert);
  bssl::UniquePtr<BIO> cert_out(BIO_new_file(cert_path, "w"));
  ASSERT_TRUE(cert_out);
  ASSERT_TRUE(PEM_write_bio_X509(cert_out.get(), cert.get()));
  cert_out.reset();

  static const uint8_t kPlaintext[] = "payload";
  ASSERT_TRUE(WriteToFile(in_path, kPlaintext, sizeof(kPlaintext) - 1));
  static const uint8_t kExisting[] = "keep";
  ASSERT_TRUE(WriteToFile(out_path, kExisting, sizeof(kExisting) - 1));
  EXPECT_EQ(kToolExitFailure,
            smimeTool({"-encrypt", "-binary", "-aes256", "-outform", "DER",
                       "-in", in_path, "-out", out_path, cert_path}));
  EXPECT_EQ("keep", ReadFileToString(out_path));
}

class SmimeComparisonTest : public ::testing::Test {
 protected:
  void SetUp() override {
    tool_ = getenv("AWSLC_TOOL_PATH");
    openssl_ = getenv("OPENSSL_TOOL_PATH");
    if (tool_ == nullptr || openssl_ == nullptr) {
      GTEST_SKIP() << "AWSLC_TOOL_PATH and OPENSSL_TOOL_PATH are required";
    }

    ASSERT_GT(createTempFILEpath(cert_path_), 0u);
    ASSERT_GT(createTempFILEpath(key_path_), 0u);
    ASSERT_GT(createTempFILEpath(in_path_), 0u);
    ASSERT_GT(createTempFILEpath(encrypted_path_), 0u);
    ASSERT_GT(createTempFILEpath(decrypted_path_), 0u);

    bssl::UniquePtr<X509> cert;
    bssl::UniquePtr<EVP_PKEY> key;
    CreateAndSignX509Certificate(cert, &key);
    ASSERT_TRUE(cert);
    ASSERT_TRUE(key);

    bssl::UniquePtr<BIO> cert_out(BIO_new_file(cert_path_, "w"));
    bssl::UniquePtr<BIO> key_out(BIO_new_file(key_path_, "w"));
    ASSERT_TRUE(cert_out);
    ASSERT_TRUE(key_out);
    ASSERT_TRUE(PEM_write_bio_X509(cert_out.get(), cert.get()));
    ASSERT_TRUE(PEM_write_bio_PrivateKey(key_out.get(), key.get(), nullptr,
                                         nullptr, 0, nullptr, nullptr));

    FILE *in_file = fopen(in_path_, "wb");
    ASSERT_TRUE(in_file);
    static const char kPlaintext[] = "test payload\n";
    ASSERT_EQ(sizeof(kPlaintext) - 1,
              fwrite(kPlaintext, 1, sizeof(kPlaintext) - 1, in_file));
    ASSERT_EQ(0, fclose(in_file));
  }

  void TearDown() override {
    if (tool_ != nullptr && openssl_ != nullptr) {
      RemoveFile(cert_path_);
      RemoveFile(key_path_);
      RemoveFile(in_path_);
      RemoveFile(encrypted_path_);
      RemoveFile(decrypted_path_);
    }
  }

  const char *tool_ = nullptr;
  const char *openssl_ = nullptr;
  char cert_path_[PATH_MAX];
  char key_path_[PATH_MAX];
  char in_path_[PATH_MAX];
  char encrypted_path_[PATH_MAX];
  char decrypted_path_[PATH_MAX];
};

TEST_F(SmimeComparisonTest, AwsLcEncryptsOpenSslDecrypts) {
  std::string encrypt =
      ShellEscape(tool_) + " smime -encrypt -binary -aes256 -outform DER -in " +
      ShellEscape(in_path_) + " -out " + ShellEscape(encrypted_path_) + " " +
      ShellEscape(cert_path_);
  ASSERT_EQ(0, ExecuteCommandExitCode(encrypt));

  std::string decrypt =
      ShellEscape(openssl_) + " smime -decrypt -inform DER -in " +
      ShellEscape(encrypted_path_) + " -inkey " + ShellEscape(key_path_) +
      " -out " + ShellEscape(decrypted_path_);
  ASSERT_EQ(0, ExecuteCommandExitCode(decrypt));
  EXPECT_EQ(ReadFileToString(in_path_), ReadFileToString(decrypted_path_));
}
