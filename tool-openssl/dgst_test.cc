// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <gtest/gtest.h>
#include <openssl/pem.h>
#include "../crypto/test/test_util.h"
#include "internal.h"
#include "test_util.h"

class DgstComparisonTest : public ::testing::Test {
 protected:
  void SetUp() override {
    // Skip gtests if env variables not set
    awslc_executable_path = getenv("AWSLC_TOOL_PATH");
    openssl_executable_path = getenv("OPENSSL_TOOL_PATH");

    ASSERT_GT(createTempFILEpath(in_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path_awslc), 0u);
    ASSERT_GT(createTempFILEpath(out_path_openssl), 0u);
    ASSERT_GT(createTempFILEpath(sig_path_awslc), 0u);
    ASSERT_GT(createTempFILEpath(sig_path_openssl), 0u);
    ASSERT_GT(createTempFILEpath(key_path), 0u);
    ASSERT_GT(createTempFILEpath(pubkey_path), 0u);
    ASSERT_GT(createTempFILEpath(protected_key_path),
              0u);  // TODO: update this to test passin

    // Create and save a private key in PEM format
    bssl::UniquePtr<EVP_PKEY> pkey(CreateTestKey(2048));
    ASSERT_TRUE(pkey);

    ScopedFILE key_file(fopen(key_path, "wb"));
    ASSERT_TRUE(key_file);
    ASSERT_TRUE(PEM_write_PrivateKey(key_file.get(), pkey.get(), nullptr,
                                     nullptr, 0, nullptr, nullptr));

    // Create a public key file
    ScopedFILE pubkey_file(fopen(pubkey_path, "wb"));
    ASSERT_TRUE(pubkey_file);
    ASSERT_TRUE(PEM_write_PUBKEY(pubkey_file.get(), pkey.get()));

    // Create a test input file with some data
    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    const char *test_data = "AWS_LC_TEST_STRING_INPUT";
    ASSERT_EQ(fwrite(test_data, 1, strlen(test_data), in_file.get()),
              strlen(test_data));

    if (awslc_executable_path == nullptr ||
        openssl_executable_path == nullptr) {
      GTEST_SKIP() << "Skipping test: AWSLC_TOOL_PATH and/or OPENSSL_TOOL_PATH "
                      "environment variables are not set";
    }
  }

  void TearDown() override {
    RemoveFile(in_path);
    RemoveFile(out_path_awslc);
    RemoveFile(out_path_openssl);
    RemoveFile(sig_path_awslc);
    RemoveFile(sig_path_openssl);
    RemoveFile(key_path);
    RemoveFile(pubkey_path);
    RemoveFile(protected_key_path);
  }

  char in_path[PATH_MAX];
  char out_path_awslc[PATH_MAX];
  char out_path_openssl[PATH_MAX];
  char sig_path_awslc[PATH_MAX];
  char sig_path_openssl[PATH_MAX];
  char key_path[PATH_MAX];
  char pubkey_path[PATH_MAX];
  char protected_key_path[PATH_MAX];
  const char *awslc_executable_path;
  const char *openssl_executable_path;
  std::string awslc_output_str;
  std::string openssl_output_str;
};

// OpenSSL versions 3.1.0 and later change from "(stdin)= " to "MD5(stdin) ="
std::string GetHash(const std::string &str) {
  size_t pos = str.find('=');
  if (pos == std::string::npos) {
    return "";
  }
  std::string result = str.substr(pos + 1);

  // OpenSSL has inconsistent leading white space
  size_t start = result.find_first_not_of(" ");
  if (start == std::string::npos) {
    return "";
  }

  if (start == 0) {
    return result;
  }

  return result.substr(start);
}

// -------------------- Dgst Options Test ---------------------------
TEST_F(DgstComparisonTest, HMAC) {
  std::string awslc_command = ShellEscape(awslc_executable_path) +
                              " dgst -hmac " + ShellEscape("test_key_string") +
                              " -out " + ShellEscape(out_path_awslc) + " " +
                              ShellEscape(in_path);

  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " dgst -hmac " +
                                ShellEscape("test_key_string") + " -out " +
                                ShellEscape(out_path_openssl) + " " +
                                ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  std::string awslc_hash = GetHash(awslc_output_str);
  std::string openssl_hash = GetHash(openssl_output_str);

  EXPECT_EQ(awslc_hash, openssl_hash);

  // binary output
  awslc_command = ShellEscape(awslc_executable_path) +
                  " dgst -hmac " + ShellEscape("test_key_string") +
                  " -binary -out " + ShellEscape(out_path_awslc) + " " +
                  ShellEscape(in_path);
  openssl_command = ShellEscape(openssl_executable_path) +
                    " dgst -hmac " + ShellEscape("test_key_string") +
                    " -binary -out " + ShellEscape(out_path_openssl) + " " +
                    ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  EXPECT_EQ(awslc_output_str, openssl_output_str);
}

// Compare -mac/-macopt, and the -hex/-binary toggle, with OpenSSL for both file
// and stdin input.
TEST_F(DgstComparisonTest, MacAndOutputMode) {
  // OpenSSL 3.x uses different labels, such as "HMAC-SHA2-256(file)= ", so the
  // labelled form is only byte-identical to OpenSSL 1.1.1.
  ASSERT_EQ(0, ExecuteCommand(ShellEscape(openssl_executable_path) +
                              " version > " + ShellEscape(out_path_openssl)));
  const bool same_labels =
      ReadFileToString(out_path_openssl).rfind("OpenSSL 1.1.1", 0) == 0;

  // The key contains a NUL and bytes that are not valid text.
  const std::string hexkey = " -macopt " + ShellEscape("hexkey:4b004cff80");
  const std::string key = " -macopt " + ShellEscape("key:test_key:string");
  const struct {
    std::string args;
    bool labelled;
  } kTests[] = {
      {"-sha256 -mac HMAC" + hexkey, true},
      {"-sha512 -mac hmac" + hexkey, true},
      {"-sha1 -mac HMAC" + key, true},
      {"-sha256 -hmac " + ShellEscape("test_key:string"), true},
      {"-sha256 -binary -hmac first -hmac second", false},
      {"-sha256 -mac HMAC" + key + hexkey, true},
      {"-sha256 -mac HMAC" + hexkey + key, true},
      {"-sha256 -r -mac HMAC" + hexkey, false},
      {"-sha256 -binary -mac HMAC" + hexkey, false},
      {"-binary -hex -sha256 -mac HMAC" + hexkey, true},
      {"-hex -binary -sha256 -mac HMAC" + hexkey, false},
      {"-sha256 -binary -hex", true},
      {"-sha256 -hex -binary", false},
      {"-sha256 -r -binary -hex", false},
      {"-sha256 -r -hex -binary", false},
  };
  for (const auto &test : kTests) {
    for (const char *input : {" ", " < "}) {
      SCOPED_TRACE(test.args + input);
      const std::string awslc_command =
          ShellEscape(awslc_executable_path) + " dgst " + test.args + " -out " +
          ShellEscape(out_path_awslc) + input + ShellEscape(in_path);
      const std::string openssl_command = ShellEscape(openssl_executable_path) +
                                          " dgst " + test.args + " -out " +
                                          ShellEscape(out_path_openssl) +
                                          input + ShellEscape(in_path);

      RunCommandsAndCompareOutput(awslc_command, openssl_command,
                                  out_path_awslc, out_path_openssl,
                                  awslc_output_str, openssl_output_str);

      EXPECT_FALSE(awslc_output_str.empty());
      if (test.labelled && !same_labels) {
        EXPECT_EQ(GetHash(awslc_output_str), GetHash(openssl_output_str));
      } else {
        EXPECT_EQ(awslc_output_str, openssl_output_str);
      }
    }
  }
}

TEST_F(DgstComparisonTest, Digest) {
  // default digest
  std::string awslc_command = ShellEscape(awslc_executable_path) +
                              " dgst -out " + ShellEscape(out_path_awslc) +
                              " " + ShellEscape(in_path);

  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " dgst -out " + ShellEscape(out_path_openssl) +
                                " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  std::string awslc_hash = GetHash(awslc_output_str);
  std::string openssl_hash = GetHash(openssl_output_str);

  EXPECT_EQ(awslc_hash, openssl_hash);

  // non-default digest + binary
  awslc_command = ShellEscape(awslc_executable_path) +
                  " dgst -sha1 -binary -out " + ShellEscape(out_path_awslc) +
                  " " + ShellEscape(in_path);
  openssl_command = ShellEscape(openssl_executable_path) +
                    " dgst -sha1 -binary -out " +
                    ShellEscape(out_path_openssl) + " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  EXPECT_EQ(awslc_output_str, openssl_output_str);
}

// -r selects coreutils-style output ("<hash> *<file>"). Compare the full
// formatted output against OpenSSL to confirm byte-for-byte parity.
TEST_F(DgstComparisonTest, Reverse) {
  std::string awslc_command = ShellEscape(awslc_executable_path) +
                              " dgst -sha256 -r -out " +
                              ShellEscape(out_path_awslc) + " " +
                              ShellEscape(in_path);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " dgst -sha256 -r -out " +
                                ShellEscape(out_path_openssl) + " " +
                                ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  EXPECT_EQ(awslc_output_str, openssl_output_str);

  // stdin input: the digest line labels the source "stdin".
  awslc_command = ShellEscape(awslc_executable_path) +
                  " dgst -sha256 -r -out " + ShellEscape(out_path_awslc) +
                  " < " + ShellEscape(in_path);
  openssl_command = ShellEscape(openssl_executable_path) +
                    " dgst -sha256 -r -out " + ShellEscape(out_path_openssl) +
                    " < " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  EXPECT_EQ(awslc_output_str, openssl_output_str);
}

TEST_F(DgstComparisonTest, SignAndVerify) {
  // default binary output
  std::string awslc_command = ShellEscape(awslc_executable_path) +
                              " dgst -sign " + ShellEscape(key_path) +
                              " -out " + ShellEscape(sig_path_awslc) + " " +
                              ShellEscape(in_path);

  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " dgst -sign " + ShellEscape(key_path) +
                                " -out " + ShellEscape(sig_path_openssl) +
                                " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, sig_path_awslc,
                              sig_path_openssl, awslc_output_str,
                              openssl_output_str);

  EXPECT_EQ(awslc_output_str, openssl_output_str);

  awslc_command = ShellEscape(awslc_executable_path) + " dgst -verify " +
                  ShellEscape(pubkey_path) + " -signature " +
                  ShellEscape(sig_path_awslc) + " -keyform " +
                  ShellEscape("PEM") + " -out " + ShellEscape(out_path_awslc) +
                  " " + ShellEscape(in_path);

  openssl_command = ShellEscape(openssl_executable_path) + " dgst -verify " +
                    ShellEscape(pubkey_path) + " -signature " +
                    ShellEscape(sig_path_openssl) + " -keyform " +
                    ShellEscape("PEM") + " -out " +
                    ShellEscape(out_path_openssl) + " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  EXPECT_EQ(awslc_output_str, openssl_output_str);

  // sigopts
  awslc_command = ShellEscape(awslc_executable_path) + " dgst -sign " +
                  ShellEscape(key_path) + " -sigopt " +
                  ShellEscape("rsa_padding_mode:pss") + " -sigopt " +
                  ShellEscape("rsa_pss_saltlen:0") + " -out " +
                  ShellEscape(sig_path_awslc) + " " + ShellEscape(in_path);

  openssl_command = ShellEscape(openssl_executable_path) + " dgst -sign " +
                    ShellEscape(key_path) + " -sigopt " +
                    ShellEscape("rsa_padding_mode:pss") + " -sigopt " +
                    ShellEscape("rsa_pss_saltlen:0") + " -out " +
                    ShellEscape(sig_path_openssl) + " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, sig_path_awslc,
                              sig_path_openssl, awslc_output_str,
                              openssl_output_str);

  EXPECT_EQ(awslc_output_str, openssl_output_str);

  awslc_command = ShellEscape(awslc_executable_path) + " dgst -verify " +
                  ShellEscape(pubkey_path) + " -signature " +
                  ShellEscape(sig_path_awslc) + " -sigopt " +
                  ShellEscape("rsa_padding_mode:pss") + " -sigopt " +
                  ShellEscape("rsa_pss_saltlen:0") + " -out " +
                  ShellEscape(out_path_awslc) + " " + ShellEscape(in_path);

  openssl_command = ShellEscape(openssl_executable_path) + " dgst -verify " +
                    ShellEscape(pubkey_path) + " -signature " +
                    ShellEscape(sig_path_openssl) + " -sigopt " +
                    ShellEscape("rsa_padding_mode:pss") + " -sigopt " +
                    ShellEscape("rsa_pss_saltlen:0") + " -out " +
                    ShellEscape(out_path_openssl) + " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  EXPECT_EQ(awslc_output_str, openssl_output_str);

  // hex output
  awslc_command = ShellEscape(awslc_executable_path) + " dgst -sign " +
                  ShellEscape(key_path) + " -hex -out " +
                  ShellEscape(sig_path_awslc) + " " + ShellEscape(in_path);

  openssl_command = ShellEscape(openssl_executable_path) + " dgst -sign " +
                    ShellEscape(key_path) + " -hex -out " +
                    ShellEscape(sig_path_openssl) + " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, sig_path_awslc,
                              sig_path_openssl, awslc_output_str,
                              openssl_output_str);

  std::string awslc_hash = GetHash(awslc_output_str);
  std::string openssl_hash = GetHash(openssl_output_str);

  EXPECT_EQ(awslc_hash, openssl_hash);
}

// Verify that dgst -verify's exit status matches OpenSSL: 0 on a good
// signature and nonzero when the signature does not match the input.
TEST_F(DgstComparisonTest, VerifyExitCode) {
  std::string sign_command = std::string(awslc_executable_path) +
                             " dgst -sign " + key_path + " -out " +
                             sig_path_awslc + " " + in_path;
  ASSERT_EQ(0, ExecuteCommandExitCode(sign_command));

  // Good signature: both exit 0.
  std::string awslc_command = std::string(awslc_executable_path) +
                              " dgst -verify " + pubkey_path + " -signature " +
                              sig_path_awslc + " " + in_path + " > " +
                              out_path_awslc + " 2>&1";
  std::string openssl_command = std::string(openssl_executable_path) +
                                " dgst -verify " + pubkey_path +
                                " -signature " + sig_path_awslc + " " +
                                in_path + " > " + out_path_openssl + " 2>&1";
  int awslc_exit = ExecuteCommandExitCode(awslc_command);
  int openssl_exit = ExecuteCommandExitCode(openssl_command);
  EXPECT_EQ(0, awslc_exit);
  EXPECT_EQ(openssl_exit, awslc_exit);

  // Bad signature: verify the untampered signature against a different file.
  char other_path[PATH_MAX];
  ASSERT_GT(createTempFILEpath(other_path), 0u);
  {
    ScopedFILE other_file(fopen(other_path, "wb"));
    ASSERT_TRUE(other_file);
    const char *tampered = "AWS_LC_TEST_STRING_INPUT_TAMPERED";
    ASSERT_EQ(fwrite(tampered, 1, strlen(tampered), other_file.get()),
              strlen(tampered));
  }

  awslc_command = std::string(awslc_executable_path) + " dgst -verify " +
                  pubkey_path + " -signature " + sig_path_awslc + " " +
                  other_path + " > " + out_path_awslc + " 2>&1";
  openssl_command = std::string(openssl_executable_path) + " dgst -verify " +
                    pubkey_path + " -signature " + sig_path_awslc + " " +
                    other_path + " > " + out_path_openssl + " 2>&1";
  awslc_exit = ExecuteCommandExitCode(awslc_command);
  openssl_exit = ExecuteCommandExitCode(openssl_command);
  EXPECT_NE(0, awslc_exit);
  EXPECT_EQ(openssl_exit, awslc_exit);

  RemoveFile(other_path);
}

class MD5ComparisonTest : public DgstComparisonTest {};

TEST_F(MD5ComparisonTest, Digest) {
  // default digest
  std::string awslc_command = ShellEscape(awslc_executable_path) +
                              " md5 -out " + ShellEscape(out_path_awslc) +
                              " " + ShellEscape(in_path);

  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " md5 -out " + ShellEscape(out_path_openssl) +
                                " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  std::string awslc_hash = GetHash(awslc_output_str);
  std::string openssl_hash = GetHash(openssl_output_str);

  EXPECT_EQ(awslc_hash, openssl_hash);
}

class SHA1ComparisonTest : public DgstComparisonTest {};

TEST_F(SHA1ComparisonTest, Digest) {
  // default digest
  std::string awslc_command = ShellEscape(awslc_executable_path) +
                              " sha1 -out " + ShellEscape(out_path_awslc) +
                              " " + ShellEscape(in_path);

  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " sha1 -out " + ShellEscape(out_path_openssl) +
                                " " + ShellEscape(in_path);

  RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                              out_path_openssl, awslc_output_str,
                              openssl_output_str);

  std::string awslc_hash = GetHash(awslc_output_str);
  std::string openssl_hash = GetHash(openssl_output_str);

  EXPECT_EQ(awslc_hash, openssl_hash);
}

class SHA2ComparisonTest : public DgstComparisonTest {};

// The SHA-2 digest commands read standard input when given no file, as in
// `... | openssl sha256`.
TEST_F(SHA2ComparisonTest, DigestStdin) {
  for (const char *name : {"sha224", "sha256", "sha384", "sha512"}) {
    SCOPED_TRACE(name);
    std::string awslc_command = ShellEscape(awslc_executable_path) + " " +
                                name + " < " + ShellEscape(in_path) + " > " +
                                ShellEscape(out_path_awslc);
    std::string openssl_command = ShellEscape(openssl_executable_path) + " " +
                                  name + " < " + ShellEscape(in_path) + " > " +
                                  ShellEscape(out_path_openssl);

    RunCommandsAndCompareOutput(awslc_command, openssl_command, out_path_awslc,
                                out_path_openssl, awslc_output_str,
                                openssl_output_str);

    std::string awslc_hash = GetHash(awslc_output_str);
    EXPECT_FALSE(awslc_hash.empty());
    EXPECT_EQ(awslc_hash, GetHash(openssl_output_str));
  }
}

class DgstTest : public ::testing::Test {
 protected:
  void SetUp() override {
    ASSERT_GT(createTempFILEpath(in_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path), 0u);
    ASSERT_GT(createTempFILEpath(sig_path), 0u);
    ASSERT_GT(createTempFILEpath(key_path), 0u);
    ASSERT_GT(createTempFILEpath(pubkey_path), 0u);
    ASSERT_GT(createTempFILEpath(protected_key_path), 0u);

    // Create and save a private key in PEM format
    bssl::UniquePtr<EVP_PKEY> pkey(CreateTestKey(2048));
    ASSERT_TRUE(pkey);

    ScopedFILE key_file(fopen(key_path, "wb"));
    ASSERT_TRUE(key_file);
    ASSERT_TRUE(PEM_write_PrivateKey(key_file.get(), pkey.get(), nullptr,
                                     nullptr, 0, nullptr, nullptr));

    // Create a public key file
    ScopedFILE pubkey_file(fopen(pubkey_path, "wb"));
    ASSERT_TRUE(pubkey_file);
    ASSERT_TRUE(PEM_write_PUBKEY(pubkey_file.get(), pkey.get()));

    // Create a password-protected private key
    ScopedFILE protected_key_file(fopen(protected_key_path, "wb"));
    ASSERT_TRUE(protected_key_file);
    ASSERT_TRUE(PEM_write_PrivateKey(
        protected_key_file.get(), pkey.get(), EVP_aes_256_cbc(),
        (unsigned char *)"testpassword", 12, nullptr, nullptr));

    // Create a test input file with some data
    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    const char *test_data = "Test data for signing and verification";
    ASSERT_EQ(fwrite(test_data, 1, strlen(test_data), in_file.get()),
              strlen(test_data));
  }

  void TearDown() override {
    RemoveFile(in_path);
    RemoveFile(out_path);
    RemoveFile(sig_path);
    RemoveFile(key_path);
    RemoveFile(pubkey_path);
    RemoveFile(protected_key_path);
  }

  // WriteInput replaces the contents of |in_path| with |data|.
  void WriteInput(const std::string &data) {
    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    ASSERT_EQ(fwrite(data.data(), 1, data.size(), in_file.get()), data.size());
  }

  // Dgst runs dgst with |args| on |in_path| and returns its -out contents.
  std::string Dgst(args_list_t args) {
    RemoveFile(out_path);
    args.push_back("-out");
    args.push_back(out_path);
    args.push_back(in_path);
    EXPECT_EQ(kToolExitSuccess, dgstTool(args));
    return ReadFileToString(out_path);
  }

  static std::string ToHex(const std::string &bytes) {
    return EncodeHex(bssl::MakeConstSpan(
        reinterpret_cast<const uint8_t *>(bytes.data()), bytes.size()));
  }

  char in_path[PATH_MAX];
  char out_path[PATH_MAX];
  char sig_path[PATH_MAX];
  char key_path[PATH_MAX];
  char pubkey_path[PATH_MAX];
  char protected_key_path[PATH_MAX];
  std::string awslc_output_str;
  std::string openssl_output_str;
};

TEST_F(DgstTest, HMAC) {
  args_list_t args = {"-hmac", "test_key_string", in_path};
  EXPECT_EQ(kToolExitSuccess, dgstTool(args));
}

// Test cases 1 and 2 from RFC 4231 (SHA-2) and RFC 2202 (SHA-1).
TEST_F(DgstTest, MacVectors) {
  const struct {
    const char *digest;
    const char *label;
    const char *mac1;
    const char *mac2;
  } kVectors[] = {
      {"-sha1", "HMAC-SHA1", "b617318655057264e28bc0b6fb378c8ef146be00",
       "effcdf6ae5eb2fa2d27416d5f184df9c259a7c79"},
      {"-sha224", "HMAC-SHA224",
       "896fb1128abbdf196832107cd49df33f47b4b1169912ba4f53684b22",
       "a30e01098bc6dbbf45690f3a7e9e6d0f8bbea2a39e6148008fd05e44"},
      {"-sha256", "HMAC-SHA256",
       "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7",
       "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"},
      {"-sha384", "HMAC-SHA384",
       "afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59c"
       "faea9ea9076ede7f4af152e8b2fa9cb6",
       "af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e"
       "8e2240ca5e69e2c78b3239ecfab21649"},
      {"-sha512", "HMAC-SHA512",
       "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cde"
       "daa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854",
       "164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea250554"
       "9758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737"},
  };
  for (const auto &vector : kVectors) {
    SCOPED_TRACE(vector.digest);
    const std::string prefix =
        std::string(vector.label) + "(" + in_path + ")= ";
    const std::string mac1 = vector.mac1, mac2 = vector.mac2;

    WriteInput("Hi There");
    const std::string key1 = "hexkey:0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0B0B0B";
    for (const char *name : {"HMAC", "hmac", "Hmac"}) {
      EXPECT_EQ(prefix + mac1 + "\n",
                Dgst({vector.digest, "-mac", name, "-macopt", key1}));
    }
    EXPECT_EQ(mac1 + " *" + in_path + "\n",
              Dgst({vector.digest, "-r", "-mac", "HMAC", "-macopt", key1}));
    EXPECT_EQ(mac1, ToHex(Dgst({vector.digest, "-binary", "-mac", "HMAC",
                                "-macopt", key1})));

    WriteInput("what do ya want for nothing?");
    const std::string line2 = prefix + mac2 + "\n";
    EXPECT_EQ(line2,
              Dgst({vector.digest, "-mac", "HMAC", "-macopt", "key:Jefe"}));
    EXPECT_EQ(line2, Dgst({vector.digest, "-hmac", "Jefe"}));
    // The key applies to every input file.
    EXPECT_EQ(line2 + line2, Dgst({vector.digest, "-mac", "HMAC", "-macopt",
                                   "key:Jefe", in_path}));
  }
}

// Derive an AWS Signature Version 4 signing key and signature as shell scripts
// do, feeding each raw HMAC output to the next step as a hexkey:. The inputs
// and results are AWS's published SigV4 example.
TEST_F(DgstTest, MacSigV4Chain) {
  std::string key = "key:AWS4wJalrXUtnFEMI/K7MDENG+bPxRfiCYEXAMPLEKEY";
  for (const char *data : {"20150830", "us-east-1", "iam", "aws4_request"}) {
    WriteInput(data);
    key = "hexkey:" +
          ToHex(Dgst({"-sha256", "-mac", "HMAC", "-macopt", key, "-binary"}));
  }
  EXPECT_EQ(
      "hexkey:"
      "c4afb1cc5771d871763a393e44b703571b55cc28424d1a5e86da6ed3c154a4b9",
      key);

  WriteInput(
      "AWS4-HMAC-SHA256\n20150830T123600Z\n"
      "20150830/us-east-1/iam/aws4_request\n"
      "f536975d06c0309214f805bb90ccff089219ecd68b2577efef23edd43b7e1a59");
  EXPECT_EQ(
      "5d672d79c15b13162d9279b0855cfba6789a8edb4c82c400e06b5924a6f2b5d7",
      ToHex(Dgst({"-sha256", "-mac", "HMAC", "-macopt", key, "-binary"})));
}

TEST_F(DgstTest, MacOptKey) {
  auto mac = [&](const args_list_t &macopts) {
    args_list_t args = {"-sha256", "-mac", "HMAC"};
    for (const auto &macopt : macopts) {
      args.push_back("-macopt");
      args.push_back(macopt);
    }
    return Dgst(args);
  };
  auto hmac = [&](const std::string &key) {
    return Dgst({"-sha256", "-hmac", key});
  };

  // The value starts after the first colon.
  EXPECT_EQ(hmac("a:b"), mac({"key:a:b"}));
  // The last key wins, whichever form it takes.
  EXPECT_NE(hmac("K"), hmac("L"));
  EXPECT_EQ(hmac("K"), mac({"key:L", "key:K"}));
  EXPECT_EQ(hmac("K"), mac({"hexkey:4c", "key:K"}));
  EXPECT_EQ(hmac("K"), mac({"key:L", "hexkey:4b"}));
  // A NUL does not end the key.
  EXPECT_NE(hmac("K"), mac({"hexkey:4b004c"}));

  // An empty key is still a keyed digest.
  const std::string empty_key_mac =
      "HMAC-SHA256(" + std::string(in_path) +
      ")= e755b906d5f59f50ad09aba49185b4abcd0c4102256aba055a7fbdd286a88610\n";
  EXPECT_EQ(empty_key_mac, mac({"key:"}));
  EXPECT_EQ(empty_key_mac, mac({"key:K", "key:"}));
  EXPECT_EQ(empty_key_mac, hmac(""));
  EXPECT_EQ(empty_key_mac, Dgst({"-sha256", "-hmac", "K", "-hmac", ""}));
}

TEST_F(DgstTest, LongHexKey) {
  // Exercise both sides of the 32767-character limit in OPENSSL_hexstr2buf.
  for (size_t len : {16383u, 16384u, 16385u}) {
    SCOPED_TRACE(len);
    const std::string key(len, 'K');
    const std::string hexkey = "hexkey:" + ToHex(key);
    EXPECT_EQ(Dgst({"-sha256", "-hmac", key}),
              Dgst({"-sha256", "-mac", "HMAC", "-macopt", hexkey}));
  }
}

// The last of -hex and -binary wins. With neither, only -sign and -verify
// default to binary.
TEST_F(DgstTest, HexBinaryToggle) {
  const struct {
    args_list_t args;
    bool default_binary;
  } kTests[] = {
      {{"-sha256"}, false},
      {{"-sha256", "-r"}, false},
      {{"-sha256", "-mac", "HMAC", "-macopt", "key:K"}, false},
      {{"-sha256", "-sign", key_path}, true},
  };
  for (const auto &test : kTests) {
    SCOPED_TRACE(test.args.back());
    auto run = [&](const args_list_t &mode) {
      args_list_t args = test.args;
      args.insert(args.end(), mode.begin(), mode.end());
      return Dgst(args);
    };
    const std::string hex = run({"-hex"});
    const std::string binary = run({"-binary"});
    ASSERT_FALSE(binary.empty());
    EXPECT_NE(std::string::npos, hex.find(ToHex(binary)));

    EXPECT_EQ(hex, run({"-binary", "-hex"}));
    EXPECT_EQ(binary, run({"-hex", "-binary"}));
    EXPECT_EQ(hex, run({"-hex", "-binary", "-hex"}));
    EXPECT_EQ(test.default_binary ? binary : hex, run({}));
  }
}

TEST_F(DgstTest, Sign) {
  args_list_t args = {"-sign", key_path, "-out", sig_path, in_path};
  EXPECT_EQ(kToolExitSuccess, dgstTool(args));
}

TEST_F(DgstTest, Verify) {
  // First create signature
  args_list_t sign_args = {"-sign", key_path, "-out", sig_path, in_path};
  EXPECT_EQ(kToolExitSuccess, dgstTool(sign_args));

  // Then verify
  args_list_t verify_args = {"-verify", pubkey_path, "-signature", sig_path,
                             in_path};
  EXPECT_EQ(kToolExitSuccess, dgstTool(verify_args));
}

// A signature that does not match the input exits nonzero.
TEST_F(DgstTest, VerifyFailureExitCode) {
  args_list_t sign_args = {"-sign", key_path, "-out", sig_path, in_path};
  EXPECT_EQ(kToolExitSuccess, dgstTool(sign_args));

  // Tamper with the signed data so verification fails.
  {
    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    const char *tampered = "AWS_LC_TEST_STRING_INPUT_TAMPERED";
    ASSERT_EQ(fwrite(tampered, 1, strlen(tampered), in_file.get()),
              strlen(tampered));
  }

  args_list_t verify_args = {"-verify", pubkey_path, "-signature", sig_path,
                             in_path};
  EXPECT_EQ(kToolExitFailure, dgstTool(verify_args));
}

TEST_F(DgstTest, DigestDefault) {
  args_list_t args = {in_path};
  EXPECT_EQ(kToolExitSuccess, dgstTool(args));
}

TEST_F(DgstTest, CustomDigest) {
  args_list_t args = {"-sha1", in_path};
  EXPECT_EQ(kToolExitSuccess, dgstTool(args));
}

TEST_F(DgstTest, FileInput) {
  // Single file input
  args_list_t single_args = {in_path};
  EXPECT_EQ(kToolExitSuccess, dgstTool(single_args));

  // Multiple file inputs
  char in_path2[PATH_MAX];
  ASSERT_GT(createTempFILEpath(in_path2), 0u);
  ScopedFILE in_file2(fopen(in_path2, "wb"));
  ASSERT_TRUE(in_file2);
  const char *test_data = "AWS_LC_TEST_STRING_INPUT_2";
  ASSERT_EQ(fwrite(test_data, 1, strlen(test_data), in_file2.get()),
            strlen(test_data));

  args_list_t multi_args = {in_path, in_path2};
  EXPECT_EQ(kToolExitSuccess, dgstTool(multi_args));

  RemoveFile(in_path2);
}

// Regression guard: -r emits coreutils format "<hash> *<file>". Pin the exact
// bytes (including the trailing newline) so the output format cannot drift.
TEST_F(DgstTest, ReverseOutput) {
  args_list_t args = {"-sha256", "-r", "-out", out_path, in_path};
  ASSERT_EQ(kToolExitSuccess, dgstTool(args));
  const std::string expected =
      "cd8465678c8a28c26d117d6215f32de0c2652cbc78d25d86baeaee5a57a8999b *" +
      std::string(in_path) + "\n";
  EXPECT_EQ(expected, ReadFileToString(out_path));
}

// The -r format is independent of the digest algorithm: the hash still comes
// first, followed by " *<file>".
TEST_F(DgstTest, ReverseOutputCustomDigest) {
  args_list_t args = {"-sha1", "-r", "-out", out_path, in_path};
  ASSERT_EQ(kToolExitSuccess, dgstTool(args));
  const std::string expected =
      "bc222991b8c14f11a3689721346090471a14adbf *" + std::string(in_path) +
      "\n";
  EXPECT_EQ(expected, ReadFileToString(out_path));
}

// -binary takes precedence over -r: the output is the raw digest bytes, not
// the coreutils text form. Locks in the documented binary-output precedence.
TEST_F(DgstTest, ReverseBinaryPrecedence) {
  args_list_t args = {"-sha256", "-r", "-binary", "-out", out_path, in_path};
  ASSERT_EQ(kToolExitSuccess, dgstTool(args));
  const uint8_t expected_bytes[] = {
      0xcd, 0x84, 0x65, 0x67, 0x8c, 0x8a, 0x28, 0xc2,
      0x6d, 0x11, 0x7d, 0x62, 0x15, 0xf3, 0x2d, 0xe0,
      0xc2, 0x65, 0x2c, 0xbc, 0x78, 0xd2, 0x5d, 0x86,
      0xba, 0xea, 0xee, 0x5a, 0x57, 0xa8, 0x99, 0x9b};
  const std::string expected(reinterpret_cast<const char *>(expected_bytes),
                             sizeof(expected_bytes));
  EXPECT_EQ(expected, ReadFileToString(out_path));
}

#if !defined(OPENSSL_WINDOWS)
// A newline in the filename is escaped as "\n" and the whole record is prefixed
// with a backslash so it stays on one line, matching OpenSSL. (Newlines are not
// valid in Windows filenames, so this case is POSIX-only.)
TEST_F(DgstTest, ReverseOutputNewlineInFilename) {
  char dir[PATH_MAX];
  ASSERT_GT(createTempDirPath(dir), 0u);
  const std::string newline_path = std::string(dir) + "/a\nb";
  {
    ScopedFILE f(fopen(newline_path.c_str(), "wb"));
    ASSERT_TRUE(f);
    const char *data = "Test data for signing and verification";
    ASSERT_EQ(fwrite(data, 1, strlen(data), f.get()), strlen(data));
  }
  args_list_t args = {"-sha256", "-r", "-out", out_path, newline_path};
  ASSERT_EQ(kToolExitSuccess, dgstTool(args));
  const std::string expected =
      "\\cd8465678c8a28c26d117d6215f32de0c2652cbc78d25d86baeaee5a57a8999b *" +
      std::string(dir) + "/a\\nb\n";
  EXPECT_EQ(expected, ReadFileToString(out_path));
  RemoveFile(newline_path.c_str());
  remove(dir);
}
#endif

class DgstOptionUsageErrorsTest : public DgstTest {
 protected:
  void TestOptionUsageErrors(const std::vector<std::string> &args) {
    args_list_t c_args;
    for (const auto &arg : args) {
      c_args.push_back(arg.c_str());
    }
    int result = dgstTool(c_args);
    ASSERT_EQ(kToolExitFailure, result);
  }
};

TEST_F(DgstOptionUsageErrorsTest, InvalidCombinations) {
  std::vector<std::vector<std::string>> invalid_combos = {
      // unsupported keyform
      {"-verify", key_path, "-signature", sig_path, "-keyform", "ENGINE",
       in_path},
      // verify without sig file
      {"-verify", key_path, "-keyform", "ENGINE", in_path},
      // hmac, verify, and sign used together
      {"-hmac", "test_key_string", "-verify", key_path, "-signature", sig_path,
       in_path},
      {"-hmac", "test_key_string", "-sign", pubkey_path, in_path},
      {"-verify", key_path, "-sign", pubkey_path, in_path},
      // wrong use of sigopt
      {"-sign", pubkey_path, "-sigopt", "abc:xyz", in_path},
      // unsupported digest
      {"-sha3224", in_path},
      // an empty key path does not fall back to an unkeyed digest
      {"-sign", "", in_path},
      {"-verify", "", "-signature", sig_path, in_path},
      {"-verify", "", in_path},
      // wrong and invalid passwords
      {"-sign", protected_key_path, "-passin", "invalid : format", "-out",
       sig_path, in_path},
      {"-sign", protected_key_path, "-passin", "pass:wrongpassword", "-out",
       sig_path, in_path}};

  for (const auto &args : invalid_combos) {
    TestOptionUsageErrors(args);
  }
}

// Invalid -mac and -macopt usage fails with an error that does not reveal the
// key, before an existing -out file is touched.
TEST_F(DgstOptionUsageErrorsTest, Mac) {
  const std::string kKey = "5ec7e75ec7e7";
  const char *const kExclusive = "cannot be used together";
  const char *const kNeedsMac = "-macopt requires -mac";
  const char *const kBadName = "Unsupported -macopt parameter";
  const char *const kBadHex = "Invalid -macopt hexkey";
  const struct {
    args_list_t args;
    const char *error;
  } kTests[] = {
      {{"-mac", "CMAC", "-macopt", "hexkey:" + kKey},
       "Unsupported -mac algorithm 'CMAC'"},
      {{"-mac", "", "-macopt", "hexkey:" + kKey},
       "Unsupported -mac algorithm ''"},
      {{"-mac", "HMAC"}, "-mac HMAC requires a key"},
      {{"-macopt", "hexkey:" + kKey}, kNeedsMac},
      {{"-hmac", kKey, "-macopt", "hexkey:" + kKey}, kNeedsMac},
      {{"-sign", key_path, "-macopt", "hexkey:" + kKey}, kNeedsMac},
      {{"-mac", "HMAC", "-macopt", kKey}, "Invalid -macopt: missing ':'"},
      {{"-mac", "HMAC", "-macopt", "digest:" + kKey}, kBadName},
      {{"-mac", "HMAC", "-macopt", "KEY:" + kKey}, kBadName},
      {{"-mac", "HMAC", "-macopt", kKey + ":" + kKey}, kBadName},
      {{"-mac", "HMAC", "-macopt", "hexkey:"}, kBadHex},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey + "0"}, kBadHex},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey + "0g"}, kBadHex},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey + ":00"}, kBadHex},
      // A later valid key does not excuse an invalid one.
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey + "0", "-macopt",
        "hexkey:" + kKey},
       kBadHex},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey, "-sigopt", "bogus:1"},
       "-sigopt cannot be used with -mac"},
      {{"-sigopt", "key:" + kKey, "-mac", "HMAC", "-macopt", "key:other"},
       "-sigopt cannot be used with -mac"},
      {{"-hmac", kKey, "-sigopt", "bogus:1"},
       "-sigopt cannot be used with -hmac"},
      {{"-sigopt", "key:" + kKey, "-hmac", "other"},
       "-sigopt cannot be used with -hmac"},
      // Only -verify reads -signature.
      {{"-hmac", kKey, "-signature", sig_path},
       "-signature cannot be used with -hmac"},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey, "-signature", sig_path},
       "-signature cannot be used with -mac"},
      {{"-sign", key_path, "-signature", sig_path},
       "-signature cannot be used with -sign"},
      // The -name=value form is not supported, and its value is not printed.
      {{"-hmac=" + kKey}, "Unknown flag: -hmac ("},
      {{"-mac", "HMAC", "-macopt=hexkey:" + kKey}, "Unknown flag: -macopt ("},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey, "-hmac", kKey},
       kExclusive},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey, "-hmac", ""}, kExclusive},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey, "-sign", key_path},
       kExclusive},
      {{"-mac", "HMAC", "-macopt", "hexkey:" + kKey, "-verify", pubkey_path,
        "-signature", sig_path},
       kExclusive},
  };
  {
    ScopedFILE out_file(fopen(out_path, "wb"));
    ASSERT_TRUE(out_file);
    ASSERT_GE(fputs("unchanged", out_file.get()), 0);
  }
  for (const auto &test : kTests) {
    args_list_t args = test.args;
    args.insert(args.end(), {"-out", out_path, in_path});
    testing::internal::CaptureStderr();
    const int result = dgstTool(args);
    const std::string err = testing::internal::GetCapturedStderr();
    SCOPED_TRACE(err);
    EXPECT_EQ(kToolExitFailure, result);
    EXPECT_NE(std::string::npos, err.find(test.error)) << test.error;
    EXPECT_EQ(std::string::npos, err.find(kKey));
    EXPECT_EQ("unchanged", ReadFileToString(out_path));
  }
}

// Test basic passin integration with password-protected key
TEST_F(DgstTest, PassinBasicIntegrationTest) {
  args_list_t args = {
      "-sign", protected_key_path, "-passin", "pass:testpassword",
      "-out",  sig_path,           in_path};
  int result = dgstTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
}

class MD5Test : public DgstTest {};

TEST_F(MD5Test, Sign) {
  args_list_t args = {in_path};
  EXPECT_EQ(kToolExitSuccess, md5Tool(args));
}

class SHA1Test : public DgstTest {};

TEST_F(SHA1Test, Sign) {
  args_list_t args = {in_path};
  EXPECT_EQ(kToolExitSuccess, sha1Tool(args));
}

// Each SHA-2 digest command produces the same output as dgst with the
// corresponding digest flag.
TEST_F(DgstTest, SHA2Commands) {
  const struct {
    tool_func_t tool;
    const char *flag;
  } kCommands[] = {
      {sha224Tool, "-sha224"},
      {sha256Tool, "-sha256"},
      {sha384Tool, "-sha384"},
      {sha512Tool, "-sha512"},
  };
  char dgst_out_path[PATH_MAX];
  ASSERT_GT(createTempFILEpath(dgst_out_path), 0u);

  for (const auto &command : kCommands) {
    SCOPED_TRACE(command.flag);
    args_list_t args = {"-r", "-out", out_path, in_path};
    ASSERT_EQ(kToolExitSuccess, command.tool(args));
    args_list_t dgst_args = {command.flag, "-r", "-out", dgst_out_path,
                             in_path};
    ASSERT_EQ(kToolExitSuccess, dgstTool(dgst_args));

    std::string out = ReadFileToString(out_path);
    EXPECT_FALSE(out.empty());
    EXPECT_EQ(ReadFileToString(dgst_out_path), out);
  }

  RemoveFile(dgst_out_path);
}

TEST_F(DgstTest, SHA256Command) {
  args_list_t args = {"-out", out_path, in_path};
  ASSERT_EQ(kToolExitSuccess, sha256Tool(args));
  const std::string expected =
      "SHA256(" + std::string(in_path) +
      ")= cd8465678c8a28c26d117d6215f32de0c2652cbc78d25d86baeaee5a57a8999b\n";
  EXPECT_EQ(expected, ReadFileToString(out_path));
}
