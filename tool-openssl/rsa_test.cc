// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include "openssl/rsa.h"
#include <gtest/gtest.h>
#include <openssl/err.h>
#include <openssl/pem.h>
#include "../crypto/test/test_util.h"
#include "internal.h"
#include "test_util.h"

RSA *CreateRSAKey();

RSA *CreateRSAKey() {
  bssl::UniquePtr<BIGNUM> bn(BN_new());
  if (!bn || !BN_set_word(bn.get(), RSA_F4)) {
    return nullptr;
  }
  bssl::UniquePtr<RSA> rsa(RSA_new());
  if (!rsa || !RSA_generate_key_ex(rsa.get(), 2048, bn.get(), nullptr)) {
    return nullptr;
  }
  return rsa.release();
}

class RSATest : public ::testing::Test {
 protected:
  void SetUp() override {
    ASSERT_GT(createTempFILEpath(in_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path), 0u);

    bssl::UniquePtr<RSA> rsa(CreateRSAKey());
    ASSERT_TRUE(rsa);

    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    ASSERT_TRUE(PEM_write_RSAPrivateKey(in_file.get(), rsa.get(), nullptr,
                                        nullptr, 0, nullptr, nullptr));
  }
  void TearDown() override {
    RemoveFile(in_path);
    RemoveFile(out_path);
  }
  char in_path[PATH_MAX];
  char out_path[PATH_MAX];
};

// ----------------------------- RSA Option Tests -----------------------------

// Test -in and -out
TEST_F(RSATest, InOut) {
  args_list_t args = {"-in", in_path, "-out", out_path};
  int result = rsaTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
  {
    ScopedFILE out_file(fopen(out_path, "rb"));
    ASSERT_TRUE(out_file);
    bssl::UniquePtr<RSA> parsed_rsa(
        PEM_read_RSAPrivateKey(out_file.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(parsed_rsa);
  }
}

// Test -modulus
TEST_F(RSATest, Modulus) {
  args_list_t args = {"-in", in_path, "-modulus"};
  int result = rsaTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
}

// Test -noout
TEST_F(RSATest, Noout) {
  args_list_t args = {"-in", in_path, "-noout"};
  int result = rsaTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
}

#if !defined(OPENSSL_WINDOWS)
// Private key output must be owner-only, including when it lands in a file that
// already exists with looser permissions.
TEST_F(RSATest, PrivateKeyFilePermissions) {
  ASSERT_EQ(0, chmod(out_path, 0666));

  args_list_t args = {"-in", in_path, "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  struct stat st;
  ASSERT_EQ(0, stat(out_path, &st));
  mode_t perms = st.st_mode & 0777;
  EXPECT_EQ(static_cast<mode_t>(perms), static_cast<mode_t>(0600))
      << "Private key file should be owner-only, got: 0" << std::oct << perms;
}

// -noout -modulus writes only the public modulus, so the output keeps the
// permissions the caller gave it.
TEST_F(RSATest, ModulusFilePermissionsUnchanged) {
  ASSERT_EQ(0, chmod(out_path, 0666));

  args_list_t args = {"-in", in_path, "-noout", "-modulus", "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  struct stat st;
  ASSERT_EQ(0, stat(out_path, &st));
  mode_t perms = st.st_mode & 0777;
  EXPECT_EQ(static_cast<mode_t>(perms), static_cast<mode_t>(0666))
      << "Public-only output should keep its mode, got: 0" << std::oct << perms;
}
#endif

// -------------------- RSA -passin Tests -------------------------------------

static const char kPassinPassword[] = "testpassword";

// Returns |rsa| as unencrypted PKCS#1 PEM, the form OpenSSL 1.1.1 rsa writes
// when no cipher is given, or an empty string on error.
static std::string PrivateKeyPEM(RSA *rsa) {
  bssl::UniquePtr<BIO> bio(BIO_new(BIO_s_mem()));
  const uint8_t *pem = nullptr;
  size_t pem_len = 0;
  if (!bio ||
      !PEM_write_bio_RSAPrivateKey(bio.get(), rsa, nullptr, nullptr, 0, nullptr,
                                   nullptr) ||
      !BIO_mem_contents(bio.get(), &pem, &pem_len)) {
    return "";
  }
  return std::string(reinterpret_cast<const char *>(pem), pem_len);
}

// Writes the same RSA key encrypted in the traditional (RFC 1423) PEM form and
// as encrypted PKCS#8, plus a certificate for that key.
class RSAPassinTest : public ::testing::Test {
 protected:
  void SetUp() override {
    ASSERT_GT(createTempFILEpath(traditional_path), 0u);
    ASSERT_GT(createTempFILEpath(pkcs8_path), 0u);
    ASSERT_GT(createTempFILEpath(cert_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path), 0u);

    bssl::UniquePtr<X509> x509;
    CreateAndSignX509Certificate(x509, &pkey);
    ASSERT_TRUE(x509);
    ASSERT_TRUE(pkey);

    ScopedFILE cert_file(fopen(cert_path, "wb"));
    ASSERT_TRUE(cert_file);
    ASSERT_TRUE(PEM_write_X509(cert_file.get(), x509.get()));

    ScopedFILE traditional_file(fopen(traditional_path, "wb"));
    ASSERT_TRUE(traditional_file);
    ASSERT_TRUE(PEM_write_RSAPrivateKey(
        traditional_file.get(), EVP_PKEY_get0_RSA(pkey.get()),
        EVP_des_ede3_cbc(), (unsigned char *)kPassinPassword,
        strlen(kPassinPassword), nullptr, nullptr));

    ScopedFILE pkcs8_file(fopen(pkcs8_path, "wb"));
    ASSERT_TRUE(pkcs8_file);
    ASSERT_TRUE(
        PEM_write_PrivateKey(pkcs8_file.get(), pkey.get(), EVP_aes_256_cbc(),
                             (unsigned char *)kPassinPassword,
                             strlen(kPassinPassword), nullptr, nullptr));
  }

  void TearDown() override {
    RemoveFile(traditional_path);
    RemoveFile(pkcs8_path);
    RemoveFile(cert_path);
    RemoveFile(out_path);
  }

  char traditional_path[PATH_MAX];
  char pkcs8_path[PATH_MAX];
  char cert_path[PATH_MAX];
  char out_path[PATH_MAX];
  bssl::UniquePtr<EVP_PKEY> pkey;
};

// `rsa -modulus -noout -passin` on an encrypted key prints exactly what
// `x509 -modulus -noout` prints for its certificate, so scripts can compare
// the two to check that a certificate belongs to a key.
TEST_F(RSAPassinTest, ModulusMatchesCertificate) {
  args_list_t x509_args = {"-in",    cert_path, "-modulus",
                           "-noout", "-out",    out_path};
  ASSERT_EQ(kToolExitSuccess, X509Tool(x509_args));
  const std::string cert_modulus = ReadFileToString(out_path);
  ASSERT_EQ(0u, cert_modulus.rfind("Modulus=", 0)) << cert_modulus;

  for (const char *key_path : {traditional_path, pkcs8_path}) {
    SCOPED_TRACE(key_path);
    args_list_t args = {"-in",      key_path, "-passin", "pass:testpassword",
                        "-modulus", "-noout", "-out",    out_path};
    ASSERT_EQ(kToolExitSuccess, rsaTool(args));
    EXPECT_EQ(cert_modulus, ReadFileToString(out_path));
  }
}

// OpenSSL 1.1.1 rsa writes the same unencrypted PKCS#1 key for either input.
TEST_F(RSAPassinTest, DecryptsKey) {
  const std::string expected = PrivateKeyPEM(EVP_PKEY_get0_RSA(pkey.get()));
  ASSERT_FALSE(expected.empty());

  for (const char *key_path : {traditional_path, pkcs8_path}) {
    SCOPED_TRACE(key_path);
    args_list_t args = {"-in",  key_path, "-passin", "pass:testpassword",
                        "-out", out_path};
    ASSERT_EQ(kToolExitSuccess, rsaTool(args));

    EXPECT_EQ(Bytes(expected), Bytes(ReadFileToString(out_path)));
  }
}

// A wrong pass phrase fails without writing any output.
TEST_F(RSAPassinTest, WrongPassphrase) {
  for (const char *key_path : {traditional_path, pkcs8_path}) {
    SCOPED_TRACE(key_path);
    RemoveFile(out_path);
    args_list_t args = {"-in",      key_path, "-passin", "pass:wrongpassword",
                        "-modulus", "-noout", "-out",    out_path};
    EXPECT_EQ(kToolExitFailure, rsaTool(args));
    EXPECT_EQ("", ReadFileToString(out_path));
  }
}

TEST_F(RSAPassinTest, LastPassinWins) {
  EXPECT_EQ(kToolExitSuccess,
            rsaTool({"-in", pkcs8_path, "-noout", "-passin", "invalid-source",
                     "-passin", "pass:testpassword"}));
  EXPECT_EQ(kToolExitFailure,
            rsaTool({"-in", pkcs8_path, "-noout", "-passin",
                     "pass:testpassword", "-passin", "pass:wrong"}));
}

#if !defined(OPENSSL_NO_TTY)
TEST_F(RSAPassinTest, ExplicitEmptyPassinPrompts) {
  const char *tool = getenv("AWSLC_TOOL_PATH");
  if (!tool) {
    GTEST_SKIP() << "AWSLC_TOOL_PATH not set";
  }
  {
    ScopedFILE file(fopen(pkcs8_path, "wb"));
    ASSERT_TRUE(file);
    ASSERT_TRUE(PEM_write_PKCS8PrivateKey(
        file.get(), pkey.get(), EVP_aes_256_cbc(), "", 0, nullptr, nullptr));
  }
  // Force the child to read the prompt response from redirected stdin, never
  // from the developer's terminal.
#if defined(OPENSSL_WINDOWS)
  const std::string env = "set \"AWSLC_CONSOLE_NO_TTY_DETECT=1\" && ";
  const char *eof = "NUL";
#else
  const std::string env = "AWSLC_CONSOLE_NO_TTY_DETECT=1 ";
  const char *eof = "/dev/null";
#endif
  auto run = [&](const char *key, const std::string &options,
                 const std::string &response) {
    return ExecuteCommandExitCode(env + ShellEscape(tool) + " rsa -in " +
                                  ShellEscape(key) + " -noout " + options +
                                  " < " + ShellEscape(response));
  };
  EXPECT_NE(0, run(pkcs8_path, "-passin pass:", eof));
  EXPECT_NE(0, run(traditional_path, "-passin pass:", eof));
  EXPECT_NE(0, run(pkcs8_path, "", eof));

  // An empty line supplies an empty password; EOF supplies no password.
  {
    ScopedFILE file(fopen(out_path, "wb"));
    ASSERT_TRUE(file);
    ASSERT_NE(EOF, fputc('\n', file.get()));
  }
  EXPECT_EQ(0, run(pkcs8_path, "-passin pass:", out_path));

  {
    ScopedFILE file(fopen(out_path, "wb"));
    ASSERT_TRUE(file);
    ASSERT_GT(fputs("testpassword\n", file.get()), -1);
  }
  EXPECT_EQ(0, run(traditional_path, "-passin pass:", out_path));
  EXPECT_NE(0, run(pkcs8_path, "-passin pass:", out_path));
}
#endif

TEST_F(RSAPassinTest, InvalidPassinSource) {
  args_list_t args = {"-in",          traditional_path, "-passin",
                      "testpassword", "-modulus",       "-noout"};
  EXPECT_EQ(kToolExitFailure, rsaTool(args));
}

// -------------------- RSA Cipher and -passout Tests -------------------------

struct RSACipherOption {
  const char *option;
  const char *dek_info;  // Cipher name in the PEM DEK-Info header.
};

static const RSACipherOption kRSACipherOptions[] = {
    {"-des3", "DES-EDE3-CBC"},
    {"-aes128", "AES-128-CBC"},
    {"-aes192", "AES-192-CBC"},
    {"-aes256", "AES-256-CBC"},
};

// Returns the start of a traditional PEM RSA key encrypted with |dek_info|.
static std::string EncryptedPEMPrefix(const char *dek_info) {
  return std::string(
             "-----BEGIN RSA PRIVATE KEY-----\n"
             "Proc-Type: 4,ENCRYPTED\n"
             "DEK-Info: ") +
         dek_info + ",";
}

class RSAPassoutTest : public RSAPassinTest {
 protected:
  // Returns whether |out_path| holds the fixture's key, readable with
  // |password|.
  bool OutputDecryptsWith(const char *password) {
    bssl::UniquePtr<EVP_PKEY> decrypted(DecryptPrivateKey(out_path, password));
    ERR_clear_error();
    return decrypted && CompareKeyEquality(pkey.get(), decrypted.get());
  }
};

// A cipher option re-encrypts a key from either input container as traditional
// PEM under the -passout pass phrase, without changing the key.
TEST_F(RSAPassoutTest, EncryptsTraditionalPEM) {
  for (const char *key_path : {traditional_path, pkcs8_path}) {
    SCOPED_TRACE(key_path);
    for (const RSACipherOption &cipher : kRSACipherOptions) {
      SCOPED_TRACE(cipher.option);
      ASSERT_EQ(kToolExitSuccess,
                rsaTool({"-in", key_path, "-passin", "pass:testpassword",
                         cipher.option, "-passout", "pass:newpassword", "-out",
                         out_path}));

      const std::string content = ReadFileToString(out_path);
      EXPECT_EQ(0u, content.rfind(EncryptedPEMPrefix(cipher.dek_info), 0))
          << content;
      EXPECT_TRUE(OutputDecryptsWith("newpassword"));
      EXPECT_FALSE(OutputDecryptsWith(kPassinPassword));
    }
  }
}

// Like OpenSSL 1.1.1, the last cipher option wins.
TEST_F(RSAPassoutTest, LastCipherWins) {
  ASSERT_EQ(
      kToolExitSuccess,
      rsaTool({"-in", pkcs8_path, "-passin", "pass:testpassword", "-des3",
               "-aes256", "-passout", "pass:newpassword", "-out", out_path}));
  EXPECT_EQ(0u, ReadFileToString(out_path).rfind(
                    EncryptedPEMPrefix("AES-256-CBC"), 0));

  ASSERT_EQ(
      kToolExitSuccess,
      rsaTool({"-in", pkcs8_path, "-passin", "pass:testpassword", "-aes256",
               "-des3", "-passout", "pass:newpassword", "-out", out_path}));
  EXPECT_EQ(0u, ReadFileToString(out_path).rfind(
                    EncryptedPEMPrefix("DES-EDE3-CBC"), 0));
}

// Like OpenSSL 1.1.1, -passout alone does not encrypt, and a cipher applies
// only to PEM private key output.
TEST_F(RSAPassoutTest, CipherAppliesOnlyToPEMPrivateKey) {
  RSA *rsa = EVP_PKEY_get0_RSA(pkey.get());
  const args_list_t base = {
      "-in",      pkcs8_path,         "-passin", "pass:testpassword",
      "-passout", "pass:newpassword", "-out",    out_path};

  ASSERT_EQ(kToolExitSuccess, rsaTool(base));
  EXPECT_EQ(Bytes(PrivateKeyPEM(rsa)), Bytes(ReadFileToString(out_path)));

  args_list_t args = base;
  args.insert(args.end(), {"-aes256", "-outform", "DER"});
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));
  uint8_t *der = nullptr;
  const int der_len = i2d_RSAPrivateKey(rsa, &der);
  ASSERT_GT(der_len, 0);
  bssl::UniquePtr<uint8_t> free_der(der);
  EXPECT_EQ(Bytes(der, static_cast<size_t>(der_len)),
            Bytes(ReadFileToString(out_path)));

  args = base;
  args.insert(args.end(), {"-aes256", "-pubout"});
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));
  std::string content = ReadFileToString(out_path);
  EXPECT_EQ(0u, content.rfind("-----BEGIN PUBLIC KEY-----\n", 0)) << content;
  EXPECT_EQ(std::string::npos, content.find("ENCRYPTED")) << content;

  args = base;
  args.insert(args.end(), {"-aes256", "-noout", "-modulus"});
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));
  content = ReadFileToString(out_path);
  EXPECT_EQ(0u, content.rfind("Modulus=", 0)) << content;
  EXPECT_EQ(std::string::npos, content.find("-----BEGIN")) << content;
}

// Like OpenSSL 1.1.1, an empty pass phrase cannot encrypt a key. Nothing is
// written.
TEST_F(RSAPassoutTest, EmptyPassphraseRejected) {
  RemoveFile(out_path);
  EXPECT_EQ(kToolExitFailure,
            rsaTool({"-in", pkcs8_path, "-passin", "pass:testpassword",
                     "-aes256", "-passout", "pass:", "-out", out_path}));
  EXPECT_EQ("", ReadFileToString(out_path));

  // -noout writes no key, so the unused pass phrase is not checked.
  EXPECT_EQ(kToolExitSuccess,
            rsaTool({"-in", pkcs8_path, "-passin", "pass:testpassword",
                     "-aes256", "-passout", "pass:", "-noout"}));
}

// Like -passin, only the last -passout is used. It must be a valid source even
// when nothing is encrypted.
TEST_F(RSAPassoutTest, LastPassoutWins) {
  EXPECT_EQ(kToolExitFailure,
            rsaTool({"-in", pkcs8_path, "-passin", "pass:testpassword",
                     "-noout", "-passout", "invalid-source"}));
  EXPECT_EQ(kToolExitFailure,
            rsaTool({"-in", pkcs8_path, "-passin", "pass:testpassword",
                     "-aes256", "-passout", "pass:newpassword", "-passout",
                     "invalid-source", "-out", out_path}));

  ASSERT_EQ(kToolExitSuccess,
            rsaTool({"-in", pkcs8_path, "-passin", "pass:testpassword",
                     "-aes256", "-passout", "invalid-source", "-passout",
                     "pass:newpassword", "-out", out_path}));
  EXPECT_TRUE(OutputDecryptsWith("newpassword"));
}

// When -passin and -passout name the same file, its first line is the input
// pass phrase and its second line is the output pass phrase.
TEST_F(RSAPassoutTest, SharedPassphraseFile) {
  char pass_path[PATH_MAX];
  ASSERT_GT(createTempFILEpath(pass_path), 0u);
  {
    ScopedFILE file(fopen(pass_path, "wb"));
    ASSERT_TRUE(file);
    ASSERT_GT(fputs("testpassword\nnewpassword\n", file.get()), -1);
  }
  const std::string source = std::string("file:") + pass_path;
  const int result = rsaTool({"-in", traditional_path, "-passin", source,
                              "-aes256", "-passout", source, "-out", out_path});
  RemoveFile(pass_path);

  ASSERT_EQ(kToolExitSuccess, result);
  EXPECT_TRUE(OutputDecryptsWith("newpassword"));
}

#if !defined(OPENSSL_NO_TTY)
// Like OpenSSL 1.1.1, a cipher without -passout prompts for the pass phrase,
// then again to verify it.
TEST_F(RSAPassoutTest, PromptsForPassphrase) {
  const char *tool = getenv("AWSLC_TOOL_PATH");
  if (!tool) {
    GTEST_SKIP() << "AWSLC_TOOL_PATH not set";
  }
  char response_path[PATH_MAX];
  ASSERT_GT(createTempFILEpath(response_path), 0u);
  // Force the child to read the prompt responses from redirected stdin, never
  // from the developer's terminal.
#if defined(OPENSSL_WINDOWS)
  const std::string env = "set \"AWSLC_CONSOLE_NO_TTY_DETECT=1\" && ";
#else
  const std::string env = "AWSLC_CONSOLE_NO_TTY_DETECT=1 ";
#endif
  auto run = [&](const char *responses) {
    {
      ScopedFILE file(fopen(response_path, "wb"));
      if (!file || fputs(responses, file.get()) < 0) {
        return -1;
      }
    }
    return ExecuteCommandExitCode(
        env + ShellEscape(tool) + " rsa -in " + ShellEscape(traditional_path) +
        " -passin pass:testpassword -aes256 -out " + ShellEscape(out_path) +
        " < " + ShellEscape(response_path));
  };
  const int matching = run("newpassword\nnewpassword\n");
  const bool decrypts = OutputDecryptsWith("newpassword");
  const int mismatched = run("newpassword\notherpassword\n");
  const int end_of_input = run("");
  RemoveFile(response_path);

  EXPECT_EQ(0, matching);
  EXPECT_TRUE(decrypts);
  EXPECT_NE(0, mismatched);
  EXPECT_NE(0, end_of_input);
}
#endif


// -------------------- RSA Option Usage Error Tests --------------------------

class RSAOptionUsageErrorsTest : public RSATest {
 protected:
  void TestOptionUsageErrors(const std::vector<std::string> &args) {
    args_list_t c_args;
    for (const auto &arg : args) {
      c_args.push_back(arg.c_str());
    }
    int result = rsaTool(c_args);
    ASSERT_EQ(kToolExitFailure, result);
  }
};

// Test invalid file path
TEST_F(RSAOptionUsageErrorsTest, InvalidFilePathTest) {
  args_list_t args = {"-in", "/nonexistent/path/to/key.pem"};
  int result = rsaTool(args);
  ASSERT_EQ(kToolExitFailure, result);
}

// -------------------- RSA Functional Unit Tests -----------------------------

class RSAFunctionalTest : public ::testing::Test {
 protected:
  void SetUp() override {
    ASSERT_GT(createTempFILEpath(in_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path), 0u);
    ASSERT_GT(createTempFILEpath(pub_path), 0u);

    rsa.reset(CreateRSAKey());
    ASSERT_TRUE(rsa);

    // Write private key in PEM format
    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    ASSERT_TRUE(PEM_write_RSAPrivateKey(in_file.get(), rsa.get(), nullptr,
                                        nullptr, 0, nullptr, nullptr));
  }

  void TearDown() override {
    RemoveFile(in_path);
    RemoveFile(out_path);
    RemoveFile(pub_path);
  }

  char in_path[PATH_MAX];
  char out_path[PATH_MAX];
  char pub_path[PATH_MAX];
  bssl::UniquePtr<RSA> rsa;
};

// Test PEM to PEM conversion (default)
TEST_F(RSAFunctionalTest, PEMtoPEMConversion) {
  args_list_t args = {"-in", in_path, "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  ScopedFILE out_file(fopen(out_path, "rb"));
  ASSERT_TRUE(out_file);
  bssl::UniquePtr<RSA> parsed_rsa(
      PEM_read_RSAPrivateKey(out_file.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(parsed_rsa);

  // Verify modulus matches
  EXPECT_EQ(BN_cmp(RSA_get0_n(rsa.get()), RSA_get0_n(parsed_rsa.get())), 0);
}

// Test PEM to DER conversion
TEST_F(RSAFunctionalTest, PEMtoDERConversion) {
  args_list_t args = {"-in", in_path, "-out", out_path, "-outform", "DER"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  ScopedFILE out_file(fopen(out_path, "rb"));
  ASSERT_TRUE(out_file);
  bssl::UniquePtr<RSA> parsed_rsa(
      d2i_RSAPrivateKey_fp(out_file.get(), nullptr));
  ASSERT_TRUE(parsed_rsa);
  EXPECT_TRUE(RSA_check_key(parsed_rsa.get()));

  // Verify modulus matches
  EXPECT_EQ(BN_cmp(RSA_get0_n(rsa.get()), RSA_get0_n(parsed_rsa.get())), 0);
}

// Test DER to PEM conversion
TEST_F(RSAFunctionalTest, DERtoPEMConversion) {
  // First create a DER input file
  char der_in_path[PATH_MAX];
  ASSERT_GT(createTempFILEpath(der_in_path), 0u);
  {
    ScopedFILE der_file(fopen(der_in_path, "wb"));
    ASSERT_TRUE(der_file);
    bssl::UniquePtr<EVP_PKEY> pkey(EVP_PKEY_new());
    ASSERT_TRUE(pkey);
    ASSERT_TRUE(EVP_PKEY_set1_RSA(pkey.get(), rsa.get()));
    ASSERT_TRUE(i2d_PrivateKey_fp(der_file.get(), pkey.get()));
  }

  args_list_t args = {"-in",  der_in_path, "-inform",  "DER",
                      "-out", out_path,    "-outform", "PEM"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  ScopedFILE out_file(fopen(out_path, "rb"));
  ASSERT_TRUE(out_file);
  bssl::UniquePtr<RSA> parsed_rsa(
      PEM_read_RSAPrivateKey(out_file.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(parsed_rsa);

  // Verify modulus matches
  EXPECT_EQ(BN_cmp(RSA_get0_n(rsa.get()), RSA_get0_n(parsed_rsa.get())), 0);

  RemoveFile(der_in_path);
}

// Test public key output
TEST_F(RSAFunctionalTest, PublicKeyOutput) {
  args_list_t args = {"-in", in_path, "-out", out_path, "-pubout"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  ScopedFILE out_file(fopen(out_path, "rb"));
  ASSERT_TRUE(out_file);
  bssl::UniquePtr<EVP_PKEY> pkey(
      PEM_read_PUBKEY(out_file.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(pkey);
  bssl::UniquePtr<RSA> parsed_rsa(EVP_PKEY_get1_RSA(pkey.get()));
  ASSERT_TRUE(parsed_rsa);

  // Verify modulus matches (public component)
  EXPECT_EQ(BN_cmp(RSA_get0_n(rsa.get()), RSA_get0_n(parsed_rsa.get())), 0);
  // Verify public exponent matches
  EXPECT_EQ(BN_cmp(RSA_get0_e(rsa.get()), RSA_get0_e(parsed_rsa.get())), 0);
  // Private key should not be present
  EXPECT_EQ(RSA_get0_d(parsed_rsa.get()), nullptr);
}

// Test public key input and output
TEST_F(RSAFunctionalTest, PublicKeyInputOutput) {
  // First create a public key input file
  {
    ScopedFILE pub_file(fopen(pub_path, "wb"));
    ASSERT_TRUE(pub_file);
    bssl::UniquePtr<EVP_PKEY> pkey(EVP_PKEY_new());
    ASSERT_TRUE(pkey);
    ASSERT_TRUE(EVP_PKEY_set1_RSA(pkey.get(), rsa.get()));
    ASSERT_TRUE(PEM_write_PUBKEY(pub_file.get(), pkey.get()));
  }

  args_list_t args = {"-in", pub_path, "-pubin", "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  ScopedFILE out_file(fopen(out_path, "rb"));
  ASSERT_TRUE(out_file);
  bssl::UniquePtr<EVP_PKEY> pkey(
      PEM_read_PUBKEY(out_file.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(pkey);
  bssl::UniquePtr<RSA> parsed_rsa(EVP_PKEY_get1_RSA(pkey.get()));
  ASSERT_TRUE(parsed_rsa);

  // Verify modulus matches
  EXPECT_EQ(BN_cmp(RSA_get0_n(rsa.get()), RSA_get0_n(parsed_rsa.get())), 0);
}

// Test public key DER to PEM conversion
TEST_F(RSAFunctionalTest, PublicKeyDERtoPEM) {
  // First create a DER public key input file
  char der_pub_path[PATH_MAX];
  ASSERT_GT(createTempFILEpath(der_pub_path), 0u);
  {
    ScopedFILE der_file(fopen(der_pub_path, "wb"));
    ASSERT_TRUE(der_file);
    bssl::UniquePtr<EVP_PKEY> pkey(EVP_PKEY_new());
    ASSERT_TRUE(pkey);
    ASSERT_TRUE(EVP_PKEY_set1_RSA(pkey.get(), rsa.get()));
    ASSERT_TRUE(i2d_PUBKEY_fp(der_file.get(), pkey.get()));
  }

  args_list_t args = {"-in",  der_pub_path, "-inform",  "DER", "-pubin",
                      "-out", out_path,     "-outform", "PEM"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  ScopedFILE out_file(fopen(out_path, "rb"));
  ASSERT_TRUE(out_file);
  bssl::UniquePtr<EVP_PKEY> pkey(
      PEM_read_PUBKEY(out_file.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(pkey);
  bssl::UniquePtr<RSA> parsed_rsa(EVP_PKEY_get1_RSA(pkey.get()));
  ASSERT_TRUE(parsed_rsa);

  // Verify modulus matches
  EXPECT_EQ(BN_cmp(RSA_get0_n(rsa.get()), RSA_get0_n(parsed_rsa.get())), 0);

  RemoveFile(der_pub_path);
}

// Test modulus output
TEST_F(RSAFunctionalTest, ModulusOutput) {
  args_list_t args = {"-in", in_path, "-modulus", "-noout"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));
  // The output goes to stdout, just verify the command succeeds
}

// Test modulus with output file
TEST_F(RSAFunctionalTest, ModulusWithOutput) {
  args_list_t args = {"-in", in_path, "-modulus", "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  // Read output and verify it contains "Modulus="
  std::string output = ReadFileToString(out_path);
  EXPECT_TRUE(output.find("Modulus=") != std::string::npos);
  EXPECT_TRUE(output.find("\n") != std::string::npos);

  // Verify the modulus hex value is present and uppercase
  const BIGNUM *n = RSA_get0_n(rsa.get());
  ASSERT_TRUE(n);
  char *hex_modulus = BN_bn2hex(n);
  ASSERT_TRUE(hex_modulus);

  // Convert to uppercase for comparison
  std::string expected_hex(hex_modulus);
  for (char &c : expected_hex) {
    c = toupper(c);
  }

  EXPECT_TRUE(output.find(expected_hex) != std::string::npos);
  OPENSSL_free(hex_modulus);
}

// Test noout option prevents key output
TEST_F(RSAFunctionalTest, NooutPreventsKeyOutput) {
  args_list_t args = {"-in", in_path, "-noout", "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  EXPECT_TRUE(ReadFileToString(out_path).empty());
}

// Test combined modulus and key output
TEST_F(RSAFunctionalTest, ModulusAndKeyOutput) {
  args_list_t args = {"-in", in_path, "-modulus", "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  std::string output = ReadFileToString(out_path);

  ASSERT_EQ(0u, output.find("Modulus="));
  const size_t newline = output.find('\n');
  ASSERT_NE(std::string::npos, newline);
  EXPECT_EQ(ReadFileToString(in_path), output.substr(newline + 1));
}

// Test DER output with public key
TEST_F(RSAFunctionalTest, PublicKeyDEROutput) {
  args_list_t args = {"-in", in_path, "-pubout", "-outform",
                      "DER", "-out",  out_path};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));

  ScopedFILE out_file(fopen(out_path, "rb"));
  ASSERT_TRUE(out_file);
  bssl::UniquePtr<EVP_PKEY> pkey(d2i_PUBKEY_fp(out_file.get(), nullptr));
  ASSERT_TRUE(pkey);
  bssl::UniquePtr<RSA> parsed_rsa(EVP_PKEY_get1_RSA(pkey.get()));
  ASSERT_TRUE(parsed_rsa);

  // Verify modulus matches
  EXPECT_EQ(BN_cmp(RSA_get0_n(rsa.get()), RSA_get0_n(parsed_rsa.get())), 0);
}

TEST_F(RSAFunctionalTest, RepeatedFormatAndFileOptions) {
  ASSERT_EQ(kToolExitSuccess,
            rsaTool({"-in", pub_path, "-in", in_path, "-inform", "DER",
                     "-inform", "PEM", "-out", pub_path, "-out", out_path,
                     "-outform", "PEM", "-outform", "DER"}));
  EXPECT_TRUE(ReadFileToString(pub_path).empty());
  ScopedFILE out_file(fopen(out_path, "rb"));
  ASSERT_TRUE(out_file);
  bssl::UniquePtr<RSA> key(d2i_RSAPrivateKey_fp(out_file.get(), nullptr));
  ASSERT_TRUE(key);
  EXPECT_EQ(0, BN_cmp(RSA_get0_n(rsa.get()), RSA_get0_n(key.get())));
}

// Test invalid inform value
TEST_F(RSAFunctionalTest, InvalidInformValue) {
  args_list_t args = {"-in", in_path, "-inform", "INVALID", "-out", out_path};
  ASSERT_EQ(kToolExitFailure, rsaTool(args));
}

// Test invalid outform value
TEST_F(RSAFunctionalTest, InvalidOutformValue) {
  args_list_t args = {"-in",      in_path, "-outform", "INVALID",
                      "-outform", "PEM",   "-out",     out_path};
  ASSERT_EQ(kToolExitFailure, rsaTool(args));
}

// Test help option
TEST_F(RSAFunctionalTest, HelpOption) {
  args_list_t args = {"-help"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args));
}

// Test case insensitive format arguments
TEST_F(RSAFunctionalTest, CaseInsensitiveFormats) {
  args_list_t args1 = {"-in", in_path, "-out", out_path, "-outform", "der"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args1));

  args_list_t args2 = {"-in", in_path, "-out", out_path, "-outform", "pem"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args2));

  args_list_t args3 = {"-in", in_path, "-out", out_path, "-outform", "DeR"};
  ASSERT_EQ(kToolExitSuccess, rsaTool(args3));
}

// -------------------- RSA OpenSSL Comparison Tests --------------------------

// Comparison tests cannot run without set up of environment variables:
// AWSLC_TOOL_PATH and OPENSSL_TOOL_PATH.

class RSAComparisonTest : public ::testing::Test {
 protected:
  void SetUp() override {
    // Skip gtests if env variables not set
    tool_executable_path = getenv("AWSLC_TOOL_PATH");
    openssl_executable_path = getenv("OPENSSL_TOOL_PATH");
    if (tool_executable_path == nullptr || openssl_executable_path == nullptr) {
      GTEST_SKIP() << "Skipping test: AWSLC_TOOL_PATH and/or OPENSSL_TOOL_PATH "
                      "environment variables are not set";
    }

    ASSERT_GT(createTempFILEpath(in_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path_tool), 0u);
    ASSERT_GT(createTempFILEpath(out_path_openssl), 0u);

    rsa.reset(CreateRSAKey());
    ASSERT_TRUE(rsa);

    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    ASSERT_TRUE(PEM_write_RSAPrivateKey(in_file.get(), rsa.get(), nullptr,
                                        nullptr, 0, nullptr, nullptr));
  }

  void TearDown() override {
    if (tool_executable_path != nullptr && openssl_executable_path != nullptr) {
      RemoveFile(in_path);
      RemoveFile(out_path_tool);
      RemoveFile(out_path_openssl);
    }
  }

  char in_path[PATH_MAX];
  char out_path_tool[PATH_MAX];
  char out_path_openssl[PATH_MAX];
  bssl::UniquePtr<RSA> rsa;
  const char *tool_executable_path;
  const char *openssl_executable_path;
  std::string tool_output_str;
  std::string openssl_output_str;
};


// RSA boundaries
const std::string RSA_BEGIN = "-----BEGIN RSA PRIVATE KEY-----";
const std::string RSA_END = "-----END RSA PRIVATE KEY-----";
const std::string MODULUS = "Modulus=";

// Test against OpenSSL output "openssl rsa -in file -modulus"
// Rsa private key is printed to stdin
TEST_F(RSAComparisonTest, RSAToolCompareModulusOpenSSL) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(in_path) + " > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(in_path) + " > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  trim(tool_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(tool_output_str, RSA_BEGIN, RSA_END, {}, {}));

  trim(openssl_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(openssl_output_str, RSA_BEGIN, RSA_END,
                                 PRIVATE_KEY_BEGIN, PRIVATE_KEY_END));
}

// Test against OpenSSL output "openssl rsa -in file -modulus -noout"
// Only modulus is printed to stdin
TEST_F(RSAComparisonTest, RSAToolCompareModulusNooutOpenSSL) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(in_path) + " -modulus -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(in_path) +
                                " -modulus -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test against OpenSSL output "openssl rsa -in file -passin pass:... -modulus
// -noout" for an encrypted key, in both the traditional and PKCS#8 PEM forms.
TEST_F(RSAComparisonTest, RSAToolCompareModulusPassinOpenSSL) {
  bssl::UniquePtr<EVP_PKEY> pkey(EVP_PKEY_new());
  ASSERT_TRUE(pkey);
  ASSERT_TRUE(EVP_PKEY_set1_RSA(pkey.get(), rsa.get()));
  static const char kPassword[] = "testpassword";

  for (bool pkcs8 : {false, true}) {
    SCOPED_TRACE(pkcs8 ? "PKCS#8" : "traditional");
    {
      ScopedFILE in_file(fopen(in_path, "wb"));
      ASSERT_TRUE(in_file);
      if (pkcs8) {
        // '0' is also the first byte of a DER SEQUENCE. A PEM preamble
        // starting with it must not lose the key on a non-seekable input.
        ASSERT_GE(fputs("0 attributes\n", in_file.get()), 0);
        ASSERT_TRUE(PEM_write_PrivateKey(
            in_file.get(), pkey.get(), EVP_aes_256_cbc(),
            (unsigned char *)kPassword, strlen(kPassword), nullptr, nullptr));
      } else {
        ASSERT_TRUE(PEM_write_RSAPrivateKey(
            in_file.get(), rsa.get(), EVP_des_ede3_cbc(),
            (unsigned char *)kPassword, strlen(kPassword), nullptr, nullptr));
      }
    }

    // Use a pipe rather than shell input redirection, which is seekable when
    // the shell opens a regular file.
#if defined(OPENSSL_WINDOWS)
    const std::string feed = "type " + ShellEscape(in_path) + " | ";
#else
    const std::string feed = "cat " + ShellEscape(in_path) + " | ";
#endif
    const std::string args =
        " rsa -passin pass:testpassword -modulus -noout > ";
    std::string tool_command = feed + ShellEscape(tool_executable_path) + args +
                               ShellEscape(out_path_tool);
    std::string openssl_command = feed + ShellEscape(openssl_executable_path) +
                                  args + ShellEscape(out_path_openssl);

    RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                                out_path_openssl, tool_output_str,
                                openssl_output_str);

    ASSERT_EQ(0u, tool_output_str.rfind(MODULUS, 0));
    ASSERT_EQ(tool_output_str, openssl_output_str);
  }
}

// Test against OpenSSL output "openssl rsa -in file -modulus -out out_file"
// Modulus and rsa private key are printed to output file
TEST_F(RSAComparisonTest, RSAToolCompareModulusOutOpenSSL) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(in_path) + " -modulus -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command =
      ShellEscape(openssl_executable_path) + " rsa -in " +
      ShellEscape(in_path) + " -modulus -out " + ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ScopedFILE tool_out_file(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out_file);
  ScopedFILE openssl_out_file(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out_file);

  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  trim(tool_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(tool_output_str, MODULUS, RSA_END, {}, {}));

  trim(openssl_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(openssl_output_str, MODULUS, RSA_END, MODULUS,
                                 PRIVATE_KEY_END));
}

// Each tool reads the key that the other encrypts. OpenSSL 3.x encrypts as
// PKCS#8 here, so only AWS-LC's output container is checked.
TEST_F(RSAComparisonTest, EncryptedKeyInterop) {
  ASSERT_EQ(kToolExitSuccess, rsaTool({"-in", in_path, "-modulus", "-noout",
                                       "-out", out_path_tool}));
  std::string expected = ReadFileToString(out_path_tool);
  trim(expected);
  ASSERT_EQ(0u, expected.rfind(MODULUS, 0)) << expected;

  const std::string encrypt = " rsa -in " + ShellEscape(in_path) +
                              " -aes256 -passout pass:newpassword -out ";
  const std::string read_modulus =
      " -passin pass:newpassword -modulus -noout -out ";

  ASSERT_EQ(0, ExecuteCommandExitCode(ShellEscape(tool_executable_path) +
                                      encrypt + ShellEscape(out_path_tool)));
  EXPECT_EQ(0u, ReadFileToString(out_path_tool)
                    .rfind(EncryptedPEMPrefix("AES-256-CBC"), 0));
  ASSERT_EQ(
      0, ExecuteCommandExitCode(ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(out_path_tool) +
                                read_modulus + ShellEscape(out_path_openssl)));
  openssl_output_str = ReadFileToString(out_path_openssl);
  trim(openssl_output_str);
  EXPECT_EQ(expected, openssl_output_str);

  ASSERT_EQ(0, ExecuteCommandExitCode(ShellEscape(openssl_executable_path) +
                                      encrypt + ShellEscape(out_path_openssl)));
  ASSERT_EQ(0,
            ExecuteCommandExitCode(ShellEscape(tool_executable_path) +
                                   " rsa -in " + ShellEscape(out_path_openssl) +
                                   read_modulus + ShellEscape(out_path_tool)));
  tool_output_str = ReadFileToString(out_path_tool);
  trim(tool_output_str);
  EXPECT_EQ(expected, tool_output_str);
}

// Test against OpenSSL output reading from stdin "openssl rsa -in"
TEST_F(RSAComparisonTest, StdinRSA) {
  std::string tool_command =
      ShellEscape(tool_executable_path) + " rsa -in " + ShellEscape(in_path) +
      " -pubout | " + ShellEscape(tool_executable_path) +
      " rsa -pubin -inform PEM -outform DER > " + ShellEscape(out_path_tool);
  std::string openssl_command =
      ShellEscape(openssl_executable_path) + " rsa -in " +
      ShellEscape(in_path) + " -pubout | " +
      ShellEscape(openssl_executable_path) +
      " rsa -pubin -inform PEM -outform DER > " + ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);

  // Keep AWS-LC's implicit DER support for pipes; 1.1.1 needs -inform DER.
  tool_command =
      ShellEscape(tool_executable_path) + " rsa -in " + ShellEscape(in_path) +
      " -pubout -outform DER | " + ShellEscape(tool_executable_path) +
      " rsa -pubin -outform PEM > " + ShellEscape(out_path_tool);
  openssl_command = ShellEscape(openssl_executable_path) + " rsa -in " +
                    ShellEscape(in_path) + " -pubout -outform DER | " +
                    ShellEscape(openssl_executable_path) +
                    " rsa -pubin -inform DER -outform PEM > " +
                    ShellEscape(out_path_openssl);


  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test against OpenSSL output "openssl rsa -in file -modulus -out out_file
// -noout" Only modulus is printed to output file
TEST_F(RSAComparisonTest, RSAToolCompareModulusOutNooutOpenSSL) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(in_path) + " -modulus -out " +
                             ShellEscape(out_path_tool) + " -noout";
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(in_path) +
                                " -modulus -out " +
                                ShellEscape(out_path_openssl) + " -noout";

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ScopedFILE tool_out_file(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out_file);
  ScopedFILE openssl_out_file(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out_file);

  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  trim(tool_output_str);
  trim(openssl_output_str);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// ---------------------- RSA Format Conversion Tests -------------------------

class RSAFormatComparisonTest : public ::testing::Test {
 protected:
  void SetUp() override {
    // Skip gtests if env variables not set
    tool_executable_path = getenv("AWSLC_TOOL_PATH");
    openssl_executable_path = getenv("OPENSSL_TOOL_PATH");
    if (tool_executable_path == nullptr || openssl_executable_path == nullptr) {
      GTEST_SKIP() << "Skipping test: AWSLC_TOOL_PATH and/or OPENSSL_TOOL_PATH "
                      "environment variables are not set";
    }

    ASSERT_GT(createTempFILEpath(priv_pem_path), 0u);
    ASSERT_GT(createTempFILEpath(priv_der_path), 0u);
    ASSERT_GT(createTempFILEpath(pub_pem_path), 0u);
    ASSERT_GT(createTempFILEpath(pub_der_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path_tool), 0u);
    ASSERT_GT(createTempFILEpath(out_path_openssl), 0u);

    rsa.reset(CreateRSAKey());
    ASSERT_TRUE(rsa);

    // Create private key PEM
    ScopedFILE priv_pem_file(fopen(priv_pem_path, "wb"));
    ASSERT_TRUE(priv_pem_file);
    ASSERT_TRUE(PEM_write_RSAPrivateKey(priv_pem_file.get(), rsa.get(), nullptr,
                                        nullptr, 0, nullptr, nullptr));
    priv_pem_file.reset();

    // Create private key DER
    ScopedFILE priv_der_file(fopen(priv_der_path, "wb"));
    ASSERT_TRUE(priv_der_file);
    bssl::UniquePtr<EVP_PKEY> pkey(EVP_PKEY_new());
    ASSERT_TRUE(pkey);
    ASSERT_TRUE(EVP_PKEY_set1_RSA(pkey.get(), rsa.get()));
    ASSERT_TRUE(i2d_PrivateKey_fp(priv_der_file.get(), pkey.get()));
    priv_der_file.reset();

    // Create public key PEM
    ScopedFILE pub_pem_file(fopen(pub_pem_path, "wb"));
    ASSERT_TRUE(pub_pem_file);
    ASSERT_TRUE(PEM_write_RSA_PUBKEY(pub_pem_file.get(), rsa.get()));
    pub_pem_file.reset();

    // Create public key DER
    ScopedFILE pub_der_file(fopen(pub_der_path, "wb"));
    ASSERT_TRUE(pub_der_file);
    ASSERT_TRUE(i2d_RSA_PUBKEY_fp(pub_der_file.get(), rsa.get()));
  }

  void TearDown() override {
    if (tool_executable_path != nullptr && openssl_executable_path != nullptr) {
      RemoveFile(priv_pem_path);
      RemoveFile(priv_der_path);
      RemoveFile(pub_pem_path);
      RemoveFile(pub_der_path);
      RemoveFile(out_path_tool);
      RemoveFile(out_path_openssl);
    }
  }

  char priv_pem_path[PATH_MAX];
  char priv_der_path[PATH_MAX];
  char pub_pem_path[PATH_MAX];
  char pub_der_path[PATH_MAX];
  char out_path_tool[PATH_MAX];
  char out_path_openssl[PATH_MAX];
  bssl::UniquePtr<RSA> rsa;
  const char *tool_executable_path;
  const char *openssl_executable_path;
  std::string tool_output_str;
  std::string openssl_output_str;
};

const std::string PUBLIC_BEGIN = "-----BEGIN PUBLIC KEY-----";
const std::string PUBLIC_END = "-----END PUBLIC KEY-----";

// Test -pubin with PEM input (default format)
TEST_F(RSAFormatComparisonTest, PubinPEM) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_pem_path) + " -pubin -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_pem_path) +
                                " -pubin -out " + ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Read and verify output files contain valid public keys
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(
      PEM_read_RSA_PUBKEY(tool_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<RSA> openssl_rsa(
      PEM_read_RSA_PUBKEY(openssl_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(openssl_rsa);

  // Compare moduli
  const BIGNUM *tool_n = RSA_get0_n(tool_rsa.get());
  const BIGNUM *openssl_n = RSA_get0_n(openssl_rsa.get());
  ASSERT_EQ(BN_cmp(tool_n, openssl_n), 0);
}

// Test -pubin with DER input using -inform DER
TEST_F(RSAFormatComparisonTest, PubinDERInput) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_der_path) +
                             " -pubin -inform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_der_path) +
                                " -pubin -inform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify both outputs are valid public keys
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(
      PEM_read_RSA_PUBKEY(tool_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<RSA> openssl_rsa(
      PEM_read_RSA_PUBKEY(openssl_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(openssl_rsa);
}

// Test -pubin with -outform DER
TEST_F(RSAFormatComparisonTest, PubinDEROutput) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_pem_path) +
                             " -pubin -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_pem_path) +
                                " -pubin -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Read DER output and verify it's valid
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(d2i_RSA_PUBKEY_fp(tool_out.get(), nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<RSA> openssl_rsa(
      d2i_RSA_PUBKEY_fp(openssl_out.get(), nullptr));
  ASSERT_TRUE(openssl_rsa);

  // Compare file contents should be identical for DER
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test -inform DER with private key
TEST_F(RSAFormatComparisonTest, PrivateKeyDERInput) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_der_path) + " -inform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_der_path) +
                                " -inform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify both outputs are valid private keys
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(
      PEM_read_RSAPrivateKey(tool_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<RSA> openssl_rsa(
      PEM_read_RSAPrivateKey(openssl_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(openssl_rsa);
}

// Test -outform DER with private key
TEST_F(RSAFormatComparisonTest, PrivateKeyDEROutput) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -outform DER -out " + ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Read DER output and verify it's valid
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(d2i_RSAPrivateKey_fp(tool_out.get(), nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<EVP_PKEY> openssl_pkey(
      d2i_PrivateKey_fp(openssl_out.get(), nullptr));
  ASSERT_TRUE(openssl_pkey);
  bssl::UniquePtr<RSA> openssl_rsa(EVP_PKEY_get1_RSA(openssl_pkey.get()));
  ASSERT_TRUE(openssl_rsa);

  // OpenSSL 3.x writes PKCS#8 here; compare keys, not containers.
  const BIGNUM *tool_n = RSA_get0_n(tool_rsa.get());
  const BIGNUM *openssl_n = RSA_get0_n(openssl_rsa.get());
  ASSERT_EQ(BN_cmp(tool_n, openssl_n), 0);
}

// Test DER to DER conversion (private key)
TEST_F(RSAFormatComparisonTest, PrivateKeyDERtoDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_der_path) +
                             " -inform DER -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_der_path) +
                                " -inform DER -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Parse and verify both outputs are valid private keys with same modulus
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(d2i_RSAPrivateKey_fp(tool_out.get(), nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<EVP_PKEY> openssl_pkey(
      d2i_PrivateKey_fp(openssl_out.get(), nullptr));
  ASSERT_TRUE(openssl_pkey);
  bssl::UniquePtr<RSA> openssl_rsa(EVP_PKEY_get1_RSA(openssl_pkey.get()));
  ASSERT_TRUE(openssl_rsa);

  // Compare moduli to ensure keys are equivalent
  const BIGNUM *tool_n = RSA_get0_n(tool_rsa.get());
  const BIGNUM *openssl_n = RSA_get0_n(openssl_rsa.get());
  ASSERT_EQ(BN_cmp(tool_n, openssl_n), 0);
}

// Test DER to PEM conversion (private key)
TEST_F(RSAFormatComparisonTest, PrivateKeyDERtoPEM) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_der_path) + " -inform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_der_path) +
                                " -inform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify PEM output
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  trim(tool_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(tool_output_str, RSA_BEGIN, RSA_END, {}, {}));
  trim(openssl_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(openssl_output_str, RSA_BEGIN, RSA_END,
                                 PRIVATE_KEY_BEGIN, PRIVATE_KEY_END));
}

// Test PEM to DER conversion (private key)
TEST_F(RSAFormatComparisonTest, PrivateKeyPEMtoDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -outform DER -out " + ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Parse and verify both outputs are valid private keys with same modulus
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(d2i_RSAPrivateKey_fp(tool_out.get(), nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<EVP_PKEY> openssl_pkey(
      d2i_PrivateKey_fp(openssl_out.get(), nullptr));
  ASSERT_TRUE(openssl_pkey);
  bssl::UniquePtr<RSA> openssl_rsa(EVP_PKEY_get1_RSA(openssl_pkey.get()));
  ASSERT_TRUE(openssl_rsa);

  // Compare moduli to ensure keys are equivalent
  const BIGNUM *tool_n = RSA_get0_n(tool_rsa.get());
  const BIGNUM *openssl_n = RSA_get0_n(openssl_rsa.get());
  ASSERT_EQ(BN_cmp(tool_n, openssl_n), 0);
}

// Test DER to DER conversion (public key with -pubin)
TEST_F(RSAFormatComparisonTest, PublicKeyDERtoDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_der_path) +
                             " -pubin -inform DER -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_der_path) +
                                " -pubin -inform DER -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // DER output should be identical
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test DER to PEM conversion (public key with -pubin)
TEST_F(RSAFormatComparisonTest, PublicKeyDERtoPEM) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_der_path) +
                             " -pubin -inform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_der_path) +
                                " -pubin -inform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify PEM output
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(
      PEM_read_RSA_PUBKEY(tool_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<RSA> openssl_rsa(
      PEM_read_RSA_PUBKEY(openssl_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(openssl_rsa);
}

// Test PEM to DER conversion (public key with -pubin)
TEST_F(RSAFormatComparisonTest, PublicKeyPEMtoDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_pem_path) +
                             " -pubin -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_pem_path) +
                                " -pubin -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // DER output should be identical
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test -pubin with -modulus and PEM input
TEST_F(RSAFormatComparisonTest, PubinModulus) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_pem_path) +
                             " -pubin -modulus -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_pem_path) +
                                " -pubin -modulus -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test -pubin with -modulus and DER input
TEST_F(RSAFormatComparisonTest, PubinModulusDERInput) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_der_path) +
                             " -pubin -inform DER -modulus -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_der_path) +
                                " -pubin -inform DER -modulus -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test -inform with modulus
TEST_F(RSAFormatComparisonTest, InformDERWithModulus) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_der_path) +
                             " -inform DER -modulus -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_der_path) +
                                " -inform DER -modulus -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test -pubout with private key PEM input (extract public key)
TEST_F(RSAFormatComparisonTest, PuboutFromPrivateKeyPEM) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) + " -pubout -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -pubout -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify both outputs are valid public keys
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(
      PEM_read_RSA_PUBKEY(tool_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<RSA> openssl_rsa(
      PEM_read_RSA_PUBKEY(openssl_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(openssl_rsa);

  // Compare moduli
  const BIGNUM *tool_n = RSA_get0_n(tool_rsa.get());
  const BIGNUM *openssl_n = RSA_get0_n(openssl_rsa.get());
  ASSERT_EQ(BN_cmp(tool_n, openssl_n), 0);
}

// Test -pubout with private key DER input using -inform DER
TEST_F(RSAFormatComparisonTest, PuboutFromPrivateKeyDERInput) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_der_path) +
                             " -inform DER -pubout -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_der_path) +
                                " -inform DER -pubout -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify both outputs are valid public keys
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(
      PEM_read_RSA_PUBKEY(tool_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<RSA> openssl_rsa(
      PEM_read_RSA_PUBKEY(openssl_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(openssl_rsa);

  // Compare moduli
  const BIGNUM *tool_n = RSA_get0_n(tool_rsa.get());
  const BIGNUM *openssl_n = RSA_get0_n(openssl_rsa.get());
  ASSERT_EQ(BN_cmp(tool_n, openssl_n), 0);
}

// Test -pubout with -outform DER (extract public key as DER)
TEST_F(RSAFormatComparisonTest, PuboutDEROutput) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -pubout -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -pubout -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Read DER output and verify it's valid
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(d2i_RSA_PUBKEY_fp(tool_out.get(), nullptr));
  ASSERT_TRUE(tool_rsa);

  ScopedFILE openssl_out(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out);
  bssl::UniquePtr<RSA> openssl_rsa(
      d2i_RSA_PUBKEY_fp(openssl_out.get(), nullptr));
  ASSERT_TRUE(openssl_rsa);

  // Compare file contents should be identical for DER
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test -pubout with -inform DER and -outform DER (DER private to DER public)
TEST_F(RSAFormatComparisonTest, PuboutDERtoDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_der_path) +
                             " -inform DER -pubout -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_der_path) +
                                " -inform DER -pubout -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // DER output should be identical
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test -pubout with -modulus
TEST_F(RSAFormatComparisonTest, PuboutWithModulus) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -pubout -modulus -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -pubout -modulus -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Read output files and verify they contain modulus and public key
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);

  // Both should contain "Modulus=" at the start
  ASSERT_TRUE(tool_output_str.find("Modulus=") != std::string::npos);
  ASSERT_TRUE(openssl_output_str.find("Modulus=") != std::string::npos);

  trim(tool_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(tool_output_str, MODULUS, PUBLIC_END, {}, {}));
  trim(openssl_output_str);
  ASSERT_TRUE(
      CheckKeyBoundaries(openssl_output_str, MODULUS, PUBLIC_END, {}, {}));
}

// Test -pubout with -modulus and -noout (only modulus from private key)
TEST_F(RSAFormatComparisonTest, PuboutWithModulusNoout) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -pubout -modulus -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -pubout -modulus -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test -pubout with DER to PEM conversion
TEST_F(RSAFormatComparisonTest, PuboutDERtoPEM) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_der_path) +
                             " -inform DER -pubout -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_der_path) +
                                " -inform DER -pubout -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify PEM output with public key boundaries
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  trim(tool_output_str);
  ASSERT_TRUE(
      CheckKeyBoundaries(tool_output_str, PUBLIC_BEGIN, PUBLIC_END, {}, {}));
  trim(openssl_output_str);
  ASSERT_TRUE(
      CheckKeyBoundaries(openssl_output_str, PUBLIC_BEGIN, PUBLIC_END, {}, {}));
}

// Test -pubout with PEM to DER conversion
TEST_F(RSAFormatComparisonTest, PuboutPEMtoDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -pubout -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -pubout -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // DER output should be identical
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test modulus output with -outform DER (should still output modulus as text)
TEST_F(RSAFormatComparisonTest, ModulusWithOutformDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -modulus -outform DER -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -modulus -outform DER -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Modulus output should be identical regardless of outform when using -noout
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test modulus with -inform DER and -outform DER, writing key to file
TEST_F(RSAFormatComparisonTest, ModulusInformOutformDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_der_path) +
                             " -inform DER -modulus -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_der_path) +
                                " -inform DER -modulus -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);
}

// Test modulus with public key and various format combinations
TEST_F(RSAFormatComparisonTest, PubinModulusInformDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_der_path) +
                             " -pubin -inform DER -modulus -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_der_path) +
                                " -pubin -inform DER -modulus -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Read output files and verify they contain modulus and public key
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);

  // Both should contain "Modulus=" at the start
  ASSERT_TRUE(tool_output_str.find("Modulus=") != std::string::npos);
  ASSERT_TRUE(openssl_output_str.find("Modulus=") != std::string::npos);
}

// Test modulus output to file (not stdout) with PEM input
TEST_F(RSAFormatComparisonTest, ModulusToFile) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) + " -modulus -out " +
                             ShellEscape(out_path_tool) + " -noout";
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -modulus -out " +
                                ShellEscape(out_path_openssl) + " -noout";

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Read files directly - they should contain only the modulus
  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  trim(tool_output_str);
  trim(openssl_output_str);
  ASSERT_EQ(tool_output_str, openssl_output_str);
  ASSERT_TRUE(tool_output_str.find("Modulus=") == 0);
}

// Test modulus with -pubout and -outform DER
TEST_F(RSAFormatComparisonTest, ModulusPuboutOutformDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -pubout -modulus -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -pubout -modulus -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);
}

// Test case-insensitive -inform option (pem, Pem, PEM)
TEST_F(RSAFormatComparisonTest, InformCaseInsensitive) {
  std::vector<std::string> formats = {"pem", "Pem", "PEM"};

  for (const auto &format : formats) {
    std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                               ShellEscape(priv_pem_path) + " -inform " +
                               ShellEscape(format) + " -out " +
                               ShellEscape(out_path_tool);
    std::string openssl_command = ShellEscape(openssl_executable_path) +
                                  " rsa -in " + ShellEscape(priv_pem_path) +
                                  " -out " + ShellEscape(out_path_openssl);

    RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                                out_path_openssl, tool_output_str,
                                openssl_output_str);

    // Verify output is valid
    ScopedFILE tool_out(fopen(out_path_tool, "rb"));
    ASSERT_TRUE(tool_out);
    bssl::UniquePtr<RSA> tool_rsa(
        PEM_read_RSAPrivateKey(tool_out.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(tool_rsa);
  }
}

// Test case-insensitive -inform DER option (der, Der, DER)
TEST_F(RSAFormatComparisonTest, InformDERCaseInsensitive) {
  std::vector<std::string> formats = {"der", "Der", "DER"};

  for (const auto &format : formats) {
    std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                               ShellEscape(priv_der_path) + " -inform " +
                               ShellEscape(format) + " -out " +
                               ShellEscape(out_path_tool);
    std::string openssl_command = ShellEscape(openssl_executable_path) +
                                  " rsa -in " + ShellEscape(priv_der_path) +
                                  " -inform DER -out " +
                                  ShellEscape(out_path_openssl);

    RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                                out_path_openssl, tool_output_str,
                                openssl_output_str);

    // Verify output is valid
    ScopedFILE tool_out(fopen(out_path_tool, "rb"));
    ASSERT_TRUE(tool_out);
    bssl::UniquePtr<RSA> tool_rsa(
        PEM_read_RSAPrivateKey(tool_out.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(tool_rsa);
  }
}

// Test case-insensitive -outform option (pem, Pem, PEM)
TEST_F(RSAFormatComparisonTest, OutformCaseInsensitive) {
  std::vector<std::string> formats = {"pem", "Pem", "PEM"};

  for (const auto &format : formats) {
    std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                               ShellEscape(priv_pem_path) + " -outform " +
                               ShellEscape(format) + " -out " +
                               ShellEscape(out_path_tool);
    std::string openssl_command = ShellEscape(openssl_executable_path) +
                                  " rsa -in " + ShellEscape(priv_pem_path) +
                                  " -out " + ShellEscape(out_path_openssl);

    RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                                out_path_openssl, tool_output_str,
                                openssl_output_str);

    // Verify output is valid PEM
    tool_output_str = ReadFileToString(out_path_tool);
    trim(tool_output_str);
    ASSERT_TRUE(
        CheckKeyBoundaries(tool_output_str, RSA_BEGIN, RSA_END, {}, {}));
  }
}

// Test case-insensitive -outform DER option (der, Der, DER)
TEST_F(RSAFormatComparisonTest, OutformDERCaseInsensitive) {
  std::vector<std::string> formats = {"der", "Der", "DER"};

  for (const auto &format : formats) {
    std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                               ShellEscape(priv_pem_path) + " -outform " +
                               ShellEscape(format) + " -out " +
                               ShellEscape(out_path_tool);
    std::string openssl_command = ShellEscape(openssl_executable_path) +
                                  " rsa -in " + ShellEscape(priv_pem_path) +
                                  " -outform DER -out " +
                                  ShellEscape(out_path_openssl);

    RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                                out_path_openssl, tool_output_str,
                                openssl_output_str);

    // Verify output is valid DER
    ScopedFILE tool_out(fopen(out_path_tool, "rb"));
    ASSERT_TRUE(tool_out);
    bssl::UniquePtr<RSA> tool_rsa(
        d2i_RSAPrivateKey_fp(tool_out.get(), nullptr));
    ASSERT_TRUE(tool_rsa);
  }
}

// Test case-insensitive formats with -pubin
TEST_F(RSAFormatComparisonTest, PubinCaseInsensitive) {
  std::vector<std::string> inform_formats = {"der", "Der", "DER"};
  std::vector<std::string> outform_formats = {"pem", "Pem", "PEM"};

  for (const auto &inform : inform_formats) {
    for (const auto &outform : outform_formats) {
      std::string tool_command = ShellEscape(tool_executable_path) +
                                 " rsa -in " + ShellEscape(pub_der_path) +
                                 " -pubin -inform " + ShellEscape(inform) +
                                 " -outform " + ShellEscape(outform) +
                                 " -out " + ShellEscape(out_path_tool);
      std::string openssl_command = ShellEscape(openssl_executable_path) +
                                    " rsa -in " + ShellEscape(pub_der_path) +
                                    " -pubin -inform DER -out " +
                                    ShellEscape(out_path_openssl);

      RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                                  out_path_openssl, tool_output_str,
                                  openssl_output_str);

      // Verify output is valid public key
      ScopedFILE tool_out(fopen(out_path_tool, "rb"));
      ASSERT_TRUE(tool_out);
      bssl::UniquePtr<RSA> tool_rsa(
          PEM_read_RSA_PUBKEY(tool_out.get(), nullptr, nullptr, nullptr));
      ASSERT_TRUE(tool_rsa);
    }
  }
}

// Test various parameter orderings with -modulus and -noout
TEST_F(RSAFormatComparisonTest, ParameterOrdering1) {
  // Test: -modulus before -noout
  std::string tool_command1 = ShellEscape(tool_executable_path) + " rsa -in " +
                              ShellEscape(priv_pem_path) +
                              " -modulus -noout > " +
                              ShellEscape(out_path_tool);
  std::string openssl_command1 = ShellEscape(openssl_executable_path) +
                                 " rsa -in " + ShellEscape(priv_pem_path) +
                                 " -modulus -noout > " +
                                 ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command1, openssl_command1, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test various parameter orderings with -out before other flags
TEST_F(RSAFormatComparisonTest, ParameterOrdering2) {
  // Test: -out before -pubout
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) + " -out " +
                             ShellEscape(out_path_tool) + " -pubout";
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -out " + ShellEscape(out_path_openssl) +
                                " -pubout";

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify both are valid public keys
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(
      PEM_read_RSA_PUBKEY(tool_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(tool_rsa);
}

// Test parameter ordering with all format flags
TEST_F(RSAFormatComparisonTest, ParameterOrdering3) {
  // Test: -outform before -inform
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) +
                             " -outform DER -inform PEM -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -inform PEM -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify DER output
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(d2i_RSAPrivateKey_fp(tool_out.get(), nullptr));
  ASSERT_TRUE(tool_rsa);
}

// Test stdout output with modulus (no -out flag)
TEST_F(RSAFormatComparisonTest, StdoutWithModulus) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(priv_pem_path) + " -modulus > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -modulus > " + ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Both should contain modulus and key
  tool_output_str = ReadFileToString(out_path_tool);
  ASSERT_TRUE(tool_output_str.find("Modulus=") != std::string::npos);
  trim(tool_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(tool_output_str, MODULUS, RSA_END, {}, {}));
}

// Test complex parameter ordering with all flags
TEST_F(RSAFormatComparisonTest, ComplexParameterOrdering) {
  // Test: flags in unusual order
  std::string tool_command = ShellEscape(tool_executable_path) +
                             " rsa -modulus -in " + ShellEscape(priv_der_path) +
                             " -pubout -inform DER -out " +
                             ShellEscape(out_path_tool) + " -outform PEM";
  std::string openssl_command =
      ShellEscape(openssl_executable_path) + " rsa -in " +
      ShellEscape(priv_der_path) +
      " -inform DER -pubout -modulus -outform PEM -out " +
      ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify output contains both modulus and public key
  tool_output_str = ReadFileToString(out_path_tool);
  ASSERT_TRUE(tool_output_str.find("Modulus=") != std::string::npos);
  trim(tool_output_str);
  ASSERT_TRUE(CheckKeyBoundaries(tool_output_str, MODULUS, PUBLIC_END, {}, {}));
}

// Test -in flag at different positions
TEST_F(RSAFormatComparisonTest, InFlagPosition) {
  // Test: -in at the end
  std::string tool_command = ShellEscape(tool_executable_path) +
                             " rsa -pubout -out " + ShellEscape(out_path_tool) +
                             " -in " + ShellEscape(priv_pem_path);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(priv_pem_path) +
                                " -pubout -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Verify output is valid public key
  ScopedFILE tool_out(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out);
  bssl::UniquePtr<RSA> tool_rsa(
      PEM_read_RSA_PUBKEY(tool_out.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(tool_rsa);
}

// Test -pubin with -modulus in different order
TEST_F(RSAFormatComparisonTest, PubinModulusOrdering) {
  // Test: -pubin after -modulus
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(pub_pem_path) +
                             " -modulus -pubin -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(pub_pem_path) +
                                " -pubin -modulus -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test against OpenSSL output "openssl rsa -in file -noout -modulus"
// Only modulus is printed to stdin (reordered parameters)
TEST_F(RSAComparisonTest, RSAToolCompareReorderedModulusNooutOpenSSL) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(in_path) + " -noout -modulus > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(in_path) +
                                " -noout -modulus > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test against OpenSSL output "openssl rsa -in file -noout -modulus -out
// out_file" Only modulus is printed to output file (reordered parameters)
TEST_F(RSAComparisonTest, RSAToolCompareReorderedModulusOutNooutOpenSSL) {
  std::string tool_command = ShellEscape(tool_executable_path) + " rsa -in " +
                             ShellEscape(in_path) + " -noout -modulus -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " rsa -in " + ShellEscape(in_path) +
                                " -noout -modulus -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  ScopedFILE tool_out_file(fopen(out_path_tool, "rb"));
  ASSERT_TRUE(tool_out_file);
  ScopedFILE openssl_out_file(fopen(out_path_openssl, "rb"));
  ASSERT_TRUE(openssl_out_file);

  tool_output_str = ReadFileToString(out_path_tool);
  openssl_output_str = ReadFileToString(out_path_openssl);
  trim(tool_output_str);
  trim(openssl_output_str);
  ASSERT_EQ(tool_output_str, openssl_output_str);
}
