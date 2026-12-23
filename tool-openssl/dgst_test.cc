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
      // hex and binary both specified
      {"-hex", "-binary", in_path},
      // wrong and invalid passwords
      {"-sign", protected_key_path, "-passin", "invalid : format", "-out",
       sig_path, in_path},
      {"-sign", protected_key_path, "-passin", "pass:wrongpassword", "-out",
       sig_path, in_path}};

  for (const auto &args : invalid_combos) {
    TestOptionUsageErrors(args);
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
