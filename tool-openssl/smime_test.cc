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
#include "smime_util.h"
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

static std::string MakeMultipartSigned(const std::string &content,
                                       const std::string &signature_base64,
                                       const std::string &eol = "\n") {
  const std::string boundary = "aws-lc-smime-test-boundary";
  return "MIME-Version: 1.0" + eol +
         "Content-Type: multipart/signed;" + eol +
         " protocol=\"application/x-pkcs7-signature\";" + eol +
         " micalg=\"sha-256\"; boundary=\"" + boundary + "\"" + eol +
         eol + "This is an S/MIME signed message" + eol + eol + "--" +
         boundary + eol + content + eol + "--" + boundary + eol +
         "Content-Type: application/x-pkcs7-signature; "
         "name=\"smime.p7s\"" +
         eol + "Content-Transfer-Encoding: base64" + eol + eol +
         signature_base64 + eol + "--" + boundary + "--" + eol;
}

static std::string BuildSignedMessage(X509 *cert, EVP_PKEY *key,
                                      const std::string &content) {
  const std::vector<uint8_t> content_bytes(content.begin(), content.end());
  std::vector<uint8_t> signature_der, output;
  if (!BuildSmimeSignedData(content_bytes, cert, key, &signature_der) ||
      !WriteSmimeSignedMessage(content_bytes, signature_der, &output)) {
    return {};
  }
  return std::string(output.begin(), output.end());
}

static bool PushContentTypeForTest(PKCS7_SIGNER_INFO *signer) {
  ASN1_OBJECT *value = OBJ_dup(OBJ_nid2obj(NID_pkcs7_data));
  X509_ATTRIBUTE *attr =
      value == nullptr
          ? nullptr
          : X509_ATTRIBUTE_create(NID_pkcs9_contentType, V_ASN1_OBJECT, value);
  if (attr == nullptr) {
    ASN1_OBJECT_free(value);
    return false;
  }
  if (!sk_X509_ATTRIBUTE_push(signer->auth_attr, attr)) {
    X509_ATTRIBUTE_free(attr);
    return false;
  }
  return true;
}

OPENSSL_BEGIN_ALLOW_DEPRECATED
static std::string BuildSignedMessageWithDigest(X509 *cert, EVP_PKEY *key,
                                                const std::string &content,
                                                const EVP_MD *digest) {
  bssl::UniquePtr<PKCS7> p7(PKCS7_new());
  if (!p7 || !PKCS7_set_type(p7.get(), NID_pkcs7_signed) ||
      !PKCS7_content_new(p7.get(), NID_pkcs7_data) ||
      !PKCS7_set_detached(p7.get(), 1)) {
    return {};
  }
  bssl::UniquePtr<PKCS7_SIGNER_INFO> signer(PKCS7_SIGNER_INFO_new());
  if (!signer || !PKCS7_SIGNER_INFO_set(signer.get(), cert, key, digest)) {
    return {};
  }
  signer->auth_attr = sk_X509_ATTRIBUTE_new_null();
  if (signer->auth_attr == nullptr ||
      !PushContentTypeForTest(signer.get()) ||
      !PKCS7_add_signer(p7.get(), signer.get())) {
    return {};
  }
  signer.release();
  if (!PKCS7_add_certificate(p7.get(), cert)) {
    return {};
  }

  BIO *p7_bio = PKCS7_dataInit(p7.get(), nullptr);
  if (p7_bio == nullptr ||
      !BIO_write_all(p7_bio, content.data(), content.size())) {
    BIO_free_all(p7_bio);
    return {};
  }
  const bool finalized = PKCS7_dataFinal(p7.get(), p7_bio);
  BIO_free_all(p7_bio);
  if (!finalized) {
    return {};
  }

  bssl::UniquePtr<BIO> der_bio(BIO_new(BIO_s_mem()));
  const uint8_t *der;
  size_t der_len;
  if (!der_bio || !i2d_PKCS7_bio(der_bio.get(), p7.get()) ||
      !BIO_mem_contents(der_bio.get(), &der, &der_len)) {
    return {};
  }
  size_t encoded_len;
  if (!EVP_EncodedLength(&encoded_len, der_len)) {
    return {};
  }
  std::vector<uint8_t> encoded(encoded_len);
  const int actual_len = EVP_EncodeBlock(encoded.data(), der, der_len);
  if (actual_len <= 0) {
    return {};
  }
  return MakeMultipartSigned(
      content, std::string(reinterpret_cast<const char *>(encoded.data()),
                           actual_len));
}
OPENSSL_END_ALLOW_DEPRECATED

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

TEST(SmimeTest, ParsesDetachedMultipartSigned) {
  for (const std::string &eol : {std::string("\n"), std::string("\r\n")}) {
    SCOPED_TRACE(eol.size());
    const std::string expected = "payload\r\n";
    const std::string input = MakeMultipartSigned(expected, "MAA=", eol);
    ParsedSmimeSignedMessage parsed;
    ASSERT_TRUE(ParseSmimeSignedMessage(
        std::vector<uint8_t>(input.begin(), input.end()), &parsed));
    EXPECT_EQ(expected,
              std::string(parsed.content.begin(), parsed.content.end()));
    EXPECT_EQ(Bytes(reinterpret_cast<const uint8_t *>("\x30\x00"), 2),
              Bytes(parsed.signature_der));
  }
}

TEST(SmimeTest, RejectsMalformedMultipartSigned) {
  const std::string valid =
      MakeMultipartSigned("payload\r\n", "MAA=");
  auto replace_once = [](std::string input, const std::string &from,
                         const std::string &to) {
    const size_t pos = input.find(from);
    EXPECT_NE(std::string::npos, pos);
    if (pos != std::string::npos) {
      input.replace(pos, from.size(), to);
    }
    return input;
  };

  std::vector<std::string> malformed = {
      replace_once(valid, "protocol=\"application/x-pkcs7-signature\"",
                   "protocol=\"text/plain\""),
      replace_once(valid, "micalg=\"sha-256\"", "micalg=\"sha-1\""),
      replace_once(valid, "boundary=\"aws-lc-smime-test-boundary\"",
                   "boundary=\"aws-lc-smime-test-boundary\"; "
                   "boundary=\"duplicate\""),
      replace_once(valid, "MAA=", "MA$="),
      replace_once(valid,
                   "--aws-lc-smime-test-boundary\npayload",
                   "--aws-lc-smime-test-boundary--\npayload"),
      replace_once(valid, "--aws-lc-smime-test-boundary--",
                   "--aws-lc-smime-test-boundary---"),
      valid + "not-whitespace",
      replace_once(valid, "Content-Transfer-Encoding: base64",
                   "Content-Transfer-Encoding: base64\n"
                   "Content-Transfer-Encoding: base64"),
  };
  std::string nul_header = valid;
  const size_t header_pos = nul_header.find("multipart/signed");
  ASSERT_NE(std::string::npos, header_pos);
  nul_header[header_pos] = '\0';
  malformed.push_back(nul_header);

  for (size_t i = 0; i < malformed.size(); i++) {
    SCOPED_TRACE(i);
    ParsedSmimeSignedMessage parsed;
    EXPECT_FALSE(ParseSmimeSignedMessage(
        std::vector<uint8_t>(malformed[i].begin(), malformed[i].end()),
        &parsed));
  }
}

TEST(SmimeTest, VerifiesOnlyWithExternalCertificate) {
  bssl::UniquePtr<X509> cert;
  bssl::UniquePtr<EVP_PKEY> key;
  CreateAndSignX509Certificate(cert, &key);
  ASSERT_TRUE(cert);
  ASSERT_TRUE(key);
  const std::string content = "PackageSigning catalog\r\n";
  const std::string input = BuildSignedMessage(cert.get(), key.get(), content);
  ASSERT_FALSE(input.empty());

  ParsedSmimeSignedMessage parsed;
  ASSERT_TRUE(ParseSmimeSignedMessage(
      std::vector<uint8_t>(input.begin(), input.end()), &parsed));
  bssl::UniquePtr<STACK_OF(X509)> certs(sk_X509_new_null());
  ASSERT_TRUE(certs);
  ASSERT_TRUE(X509_up_ref(cert.get()));
  ASSERT_TRUE(sk_X509_push(certs.get(), cert.get()));

  std::vector<uint8_t> verified;
  ASSERT_TRUE(VerifySmimeSignedMessage(parsed, certs.get(), &verified));
  EXPECT_EQ(content, std::string(verified.begin(), verified.end()));

  ParsedSmimeSignedMessage tampered = parsed;
  ASSERT_FALSE(tampered.content.empty());
  tampered.content[0] ^= 1;
  verified.assign(1, 1);
  EXPECT_FALSE(VerifySmimeSignedMessage(tampered, certs.get(), &verified));
  EXPECT_TRUE(verified.empty());

  bssl::UniquePtr<X509> other_cert;
  CreateAndSignX509Certificate(other_cert, nullptr);
  ASSERT_TRUE(other_cert);
  bssl::UniquePtr<STACK_OF(X509)> other_certs(sk_X509_new_null());
  ASSERT_TRUE(other_certs);
  ASSERT_TRUE(X509_up_ref(other_cert.get()));
  ASSERT_TRUE(sk_X509_push(other_certs.get(), other_cert.get()));
  EXPECT_FALSE(
      VerifySmimeSignedMessage(parsed, other_certs.get(), &verified));
  EXPECT_TRUE(verified.empty());

  ParsedSmimeSignedMessage trailing_der = parsed;
  trailing_der.signature_der.push_back(0);
  EXPECT_FALSE(
      VerifySmimeSignedMessage(trailing_der, certs.get(), &verified));
  EXPECT_TRUE(verified.empty());
}

TEST(SmimeTest, CanonicalizesTextForSigning) {
  const std::vector<std::pair<std::string, std::string>> cases = {
      {"", ""},
      {"text", "text"},
      {"text\n", "text\r\n"},
      {"text\r\n", "text\r\n"},
      {"text\r\r\n", "text\r\n"},
      {"a\rb", "a\rb"},
      {"text\r", "text"},
      {"\n\n", "\r\n\r\n"},
  };
  for (const auto &test : cases) {
    SCOPED_TRACE(test.first);
    std::vector<uint8_t> input(test.first.begin(), test.first.end());
    std::vector<uint8_t> output;
    ASSERT_TRUE(CanonicalizeSmimeText(input, &output));
    EXPECT_EQ(test.second, std::string(output.begin(), output.end()));
  }
}

OPENSSL_BEGIN_ALLOW_DEPRECATED
TEST(SmimeTest, ProducesExpectedSignedAttributes) {
  bssl::UniquePtr<X509> cert;
  bssl::UniquePtr<EVP_PKEY> key;
  CreateAndSignX509Certificate(cert, &key);
  ASSERT_TRUE(cert);
  ASSERT_TRUE(key);

  const std::vector<uint8_t> input = {'c', 'a', 't', 'a', 'l', 'o', 'g', '\n'};
  std::vector<uint8_t> canonical, signature_der, message;
  ASSERT_TRUE(CanonicalizeSmimeText(input, &canonical));
  ASSERT_TRUE(
      BuildSmimeSignedData(canonical, cert.get(), key.get(), &signature_der));
  ASSERT_TRUE(WriteSmimeSignedMessage(canonical, signature_der, &message));

  const uint8_t *der = signature_der.data();
  bssl::UniquePtr<PKCS7> p7(
      d2i_PKCS7(nullptr, &der, signature_der.size()));
  ASSERT_TRUE(p7);
  ASSERT_EQ(signature_der.data() + signature_der.size(), der);
  ASSERT_TRUE(PKCS7_is_detached(p7.get()));
  ASSERT_EQ(1u, sk_X509_num(p7->d.sign->cert));
  STACK_OF(PKCS7_SIGNER_INFO) *signers = PKCS7_get_signer_info(p7.get());
  ASSERT_EQ(1u, sk_PKCS7_SIGNER_INFO_num(signers));
  PKCS7_SIGNER_INFO *signer = sk_PKCS7_SIGNER_INFO_value(signers, 0);

  for (int nid : {NID_pkcs9_contentType, NID_pkcs9_signingTime,
                  NID_pkcs9_messageDigest, NID_SMIMECapabilities}) {
    SCOPED_TRACE(nid);
    size_t count = 0;
    for (size_t i = 0; i < sk_X509_ATTRIBUTE_num(signer->auth_attr); i++) {
      X509_ATTRIBUTE *attr = sk_X509_ATTRIBUTE_value(signer->auth_attr, i);
      if (OBJ_obj2nid(X509_ATTRIBUTE_get0_object(attr)) == nid) {
        count++;
      }
    }
    EXPECT_EQ(1u, count);
  }

  ASN1_TYPE *content_type =
      PKCS7_get_signed_attribute(signer, NID_pkcs9_contentType);
  ASSERT_TRUE(content_type);
  ASSERT_EQ(V_ASN1_OBJECT, content_type->type);
  EXPECT_EQ(NID_pkcs7_data, OBJ_obj2nid(content_type->value.object));
  ASN1_TYPE *signing_time =
      PKCS7_get_signed_attribute(signer, NID_pkcs9_signingTime);
  ASSERT_TRUE(signing_time);
  EXPECT_TRUE(ASN1_TIME_check(signing_time->value.asn1_string));
  ASN1_TYPE *capabilities =
      PKCS7_get_signed_attribute(signer, NID_SMIMECapabilities);
  ASSERT_TRUE(capabilities);
  EXPECT_EQ(V_ASN1_SEQUENCE, capabilities->type);

  uint8_t expected_digest[EVP_MAX_MD_SIZE];
  unsigned int expected_digest_len;
  ASSERT_TRUE(EVP_Digest(canonical.data(), canonical.size(), expected_digest,
                         &expected_digest_len, EVP_sha256(), nullptr));
  ASN1_TYPE *digest =
      PKCS7_get_signed_attribute(signer, NID_pkcs9_messageDigest);
  ASSERT_TRUE(digest);
  ASSERT_EQ(V_ASN1_OCTET_STRING, digest->type);
  EXPECT_EQ(Bytes(expected_digest, expected_digest_len),
            Bytes(digest->value.octet_string->data,
                  digest->value.octet_string->length));

  ParsedSmimeSignedMessage parsed;
  ASSERT_TRUE(ParseSmimeSignedMessage(message, &parsed));
  EXPECT_EQ(Bytes(canonical), Bytes(parsed.content));
  bssl::UniquePtr<STACK_OF(X509)> certs(sk_X509_new_null());
  ASSERT_TRUE(certs);
  ASSERT_TRUE(X509_up_ref(cert.get()));
  ASSERT_TRUE(sk_X509_push(certs.get(), cert.get()));
  std::vector<uint8_t> verified;
  ASSERT_TRUE(VerifySmimeSignedMessage(parsed, certs.get(), &verified));
  EXPECT_EQ(Bytes(canonical), Bytes(verified));
}
OPENSSL_END_ALLOW_DEPRECATED

TEST(SmimeTest, RejectsMismatchedSigningKey) {
  bssl::UniquePtr<X509> cert;
  bssl::UniquePtr<EVP_PKEY> key, other_key;
  CreateAndSignX509Certificate(cert, &key);
  bssl::UniquePtr<X509> other_cert;
  CreateAndSignX509Certificate(other_cert, &other_key);
  ASSERT_TRUE(cert);
  ASSERT_TRUE(key);
  ASSERT_TRUE(other_key);
  std::vector<uint8_t> signature;
  EXPECT_FALSE(BuildSmimeSignedData({}, cert.get(), other_key.get(),
                                    &signature));
  EXPECT_TRUE(signature.empty());
}

TEST(SmimeTest, SignRequiresExactForm) {
  const args_list_t valid = {"-sign", "-signer", "cert", "-inkey", "key"};
  const std::vector<std::pair<std::string, bool>> required = {
      {"-sign", false}, {"-signer", true}, {"-inkey", true},
  };
  for (const auto &option : required) {
    SCOPED_TRACE(option.first);
    args_list_t args = valid;
    auto it = std::find(args.begin(), args.end(), option.first);
    ASSERT_NE(args.end(), it);
    args.erase(it, it + (option.second ? 2 : 1));
    EXPECT_EQ(kToolExitFailure, smimeTool(args));

    args = valid;
    auto pos = args.insert(args.end(), option.first);
    if (option.second) {
      auto original = std::find(valid.begin(), valid.end(), option.first);
      args.insert(pos + 1, *(original + 1));
    }
    EXPECT_EQ(kToolExitFailure, smimeTool(args));
  }

  args_list_t args = valid;
  args.push_back("unexpected");
  EXPECT_EQ(kToolExitFailure, smimeTool(args));
}

TEST(SmimeTest, RejectsSignerDigestThatDisagreesWithMicalg) {
  bssl::UniquePtr<X509> cert;
  bssl::UniquePtr<EVP_PKEY> key;
  CreateAndSignX509Certificate(cert, &key);
  ASSERT_TRUE(cert);
  ASSERT_TRUE(key);
  const std::string content = "PackageSigning catalog\r\n";
  const std::string input = BuildSignedMessageWithDigest(
      cert.get(), key.get(), content, EVP_sha1());
  ASSERT_FALSE(input.empty());

  ParsedSmimeSignedMessage parsed;
  ASSERT_TRUE(ParseSmimeSignedMessage(
      std::vector<uint8_t>(input.begin(), input.end()), &parsed));
  bssl::UniquePtr<STACK_OF(X509)> certs(sk_X509_new_null());
  ASSERT_TRUE(certs);
  ASSERT_TRUE(X509_up_ref(cert.get()));
  ASSERT_TRUE(sk_X509_push(certs.get(), cert.get()));

  std::vector<uint8_t> verified = {1};
  EXPECT_FALSE(VerifySmimeSignedMessage(parsed, certs.get(), &verified));
  EXPECT_TRUE(verified.empty());
}

TEST(SmimeTest, VerifyRequiresExactForm) {
  const args_list_t valid = {"-verify", "-certfile", "cert", "-nointern",
                             "-noverify"};
  const std::vector<std::pair<std::string, bool>> required = {
      {"-verify", false}, {"-certfile", true}, {"-nointern", false},
      {"-noverify", false},
  };
  for (const auto &option : required) {
    SCOPED_TRACE(option.first);
    args_list_t args = valid;
    auto it = std::find(args.begin(), args.end(), option.first);
    ASSERT_NE(args.end(), it);
    args.erase(it, it + (option.second ? 2 : 1));
    EXPECT_EQ(kToolExitFailure, smimeTool(args));

    args = valid;
    auto pos = args.insert(args.end(), option.first);
    if (option.second) {
      auto original = std::find(valid.begin(), valid.end(), option.first);
      args.insert(pos + 1, *(original + 1));
    }
    EXPECT_EQ(kToolExitFailure, smimeTool(args));
  }

  args_list_t args = valid;
  args.push_back("unexpected");
  EXPECT_EQ(kToolExitFailure, smimeTool(args));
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
    ASSERT_GT(createTempFILEpath(signed_path_), 0u);
    ASSERT_GT(createTempFILEpath(verified_path_), 0u);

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
      RemoveFile(signed_path_);
      RemoveFile(verified_path_);
    }
  }

  const char *tool_ = nullptr;
  const char *openssl_ = nullptr;
  char cert_path_[PATH_MAX];
  char key_path_[PATH_MAX];
  char in_path_[PATH_MAX];
  char encrypted_path_[PATH_MAX];
  char decrypted_path_[PATH_MAX];
  char signed_path_[PATH_MAX];
  char verified_path_[PATH_MAX];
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

TEST_F(SmimeComparisonTest, OpenSslSignsAwsLcVerifies) {
  std::string sign = ShellEscape(openssl_) + " smime -sign -signer " +
                     ShellEscape(cert_path_) + " -inkey " +
                     ShellEscape(key_path_) + " -in " +
                     ShellEscape(in_path_) + " -out " +
                     ShellEscape(signed_path_);
  ASSERT_EQ(0, ExecuteCommandExitCode(sign));

  std::string verify = ShellEscape(tool_) +
                       " smime -verify -certfile " +
                       ShellEscape(cert_path_) +
                       " -nointern -noverify < " +
                       ShellEscape(signed_path_) + " > " +
                       ShellEscape(verified_path_);
  ASSERT_EQ(0, ExecuteCommandExitCode(verify));
  EXPECT_EQ("test payload\r\n", ReadFileToString(verified_path_));
}

TEST_F(SmimeComparisonTest, AwsLcSignsOpenSslVerifies) {
  std::string sign = ShellEscape(tool_) + " smime -sign -signer " +
                     ShellEscape(cert_path_) + " -inkey " +
                     ShellEscape(key_path_) + " < " +
                     ShellEscape(in_path_) + " > " +
                     ShellEscape(signed_path_);
  ASSERT_EQ(0, ExecuteCommandExitCode(sign));

  std::string verify = ShellEscape(openssl_) +
                       " smime -verify -certfile " +
                       ShellEscape(cert_path_) +
                       " -nointern -noverify -in " +
                       ShellEscape(signed_path_) + " -out " +
                       ShellEscape(verified_path_);
  ASSERT_EQ(0, ExecuteCommandExitCode(verify));
  EXPECT_EQ("test payload\r\n", ReadFileToString(verified_path_));
}
