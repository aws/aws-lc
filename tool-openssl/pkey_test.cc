// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <gtest/gtest.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/pem.h>
#include <fcntl.h>
#include <cctype>
#include <cerrno>
#include <functional>
#include "../crypto/test/test_util.h"
#include "internal.h"
#include "test_util.h"

// Helper function to create a test key
EVP_PKEY *CreateTestKey(int key_bits) {
  bssl::UniquePtr<EVP_PKEY> pkey(EVP_PKEY_new());
  if (!pkey) {
    return nullptr;
  }

  bssl::UniquePtr<RSA> rsa(RSA_new());
  bssl::UniquePtr<BIGNUM> bn(BN_new());
  if (!bn || !BN_set_word(bn.get(), RSA_F4) ||
      !RSA_generate_key_ex(rsa.get(), key_bits, bn.get(), nullptr) ||
      !EVP_PKEY_assign_RSA(pkey.get(), rsa.release())) {
    return nullptr;
  }

  return pkey.release();
}

class PKeyTest : public ::testing::Test {
 protected:
  void SetUp() override {
    ASSERT_GT(createTempFILEpath(in_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path), 0u);
    ASSERT_GT(createTempFILEpath(der_key_path), 0u);

    // Create and save a private key in PEM format
    bssl::UniquePtr<EVP_PKEY> pkey(CreateTestKey(2048));
    ASSERT_TRUE(pkey);

    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    ASSERT_TRUE(PEM_write_PrivateKey(in_file.get(), pkey.get(), nullptr,
                                     nullptr, 0, nullptr, nullptr));

    // Create a DER format key
    ScopedFILE der_file(fopen(der_key_path, "wb"));
    ASSERT_TRUE(der_file);
    ASSERT_TRUE(i2d_PrivateKey_fp(der_file.get(), pkey.get()));
  }

  void TearDown() override {
    RemoveFile(in_path);
    RemoveFile(out_path);
    RemoveFile(der_key_path);
  }

  char in_path[PATH_MAX];
  char out_path[PATH_MAX];
  char der_key_path[PATH_MAX];
};

// ----------------------------- PKey Option Tests -----------------------------

// Test -in and -out
TEST_F(PKeyTest, InOut) {
  args_list_t args = {"-in", in_path, "-out", out_path};
  int result = pkeyTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
  {
    ScopedFILE out_file(fopen(out_path, "rb"));
    ASSERT_TRUE(out_file);
    bssl::UniquePtr<EVP_PKEY> parsed_pkey(
        PEM_read_PrivateKey(out_file.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(parsed_pkey);
  }
}

// Test -inform DER
TEST_F(PKeyTest, InformDER) {
  args_list_t args = {"-in", der_key_path, "-inform", "DER", "-out", out_path};
  int result = pkeyTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
  {
    ScopedFILE out_file(fopen(out_path, "rb"));
    ASSERT_TRUE(out_file);
    bssl::UniquePtr<EVP_PKEY> parsed_pkey(
        PEM_read_PrivateKey(out_file.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(parsed_pkey);
  }
}

// Test -outform DER
TEST_F(PKeyTest, OutformDER) {
  args_list_t args = {"-in", in_path, "-outform", "DER", "-out", out_path};
  int result = pkeyTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
  {
    ScopedFILE out_file(fopen(out_path, "rb"));
    ASSERT_TRUE(out_file);
    bssl::UniquePtr<EVP_PKEY> parsed_pkey(
        d2i_PrivateKey_fp(out_file.get(), nullptr));
    ASSERT_TRUE(parsed_pkey);
  }
}

// Test -pubout
TEST_F(PKeyTest, Pubout) {
  args_list_t args = {"-in", in_path, "-pubout", "-out", out_path};
  int result = pkeyTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
  {
    ScopedFILE out_file(fopen(out_path, "rb"));
    ASSERT_TRUE(out_file);
    bssl::UniquePtr<EVP_PKEY> parsed_pkey(
        PEM_read_PUBKEY(out_file.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(parsed_pkey);
  }
}

// Test -pubin
TEST_F(PKeyTest, Pubin) {
  // First create a public key file
  {
    args_list_t args = {"-in", in_path, "-pubout", "-out", out_path};
    int result = pkeyTool(args);
    ASSERT_EQ(kToolExitSuccess, result);
  }

  // Then test reading it with -pubin
  {
    char temp_out[PATH_MAX];
    ASSERT_GT(createTempFILEpath(temp_out), 0u);

    args_list_t args = {"-in", out_path, "-pubin", "-out", temp_out};
    int result = pkeyTool(args);
    ASSERT_EQ(kToolExitSuccess, result);

    ScopedFILE out_file(fopen(temp_out, "rb"));
    ASSERT_TRUE(out_file);
    bssl::UniquePtr<EVP_PKEY> parsed_pkey(
        PEM_read_PUBKEY(out_file.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(parsed_pkey);

    RemoveFile(temp_out);
  }
}

// Test -text
TEST_F(PKeyTest, Text) {
  args_list_t args = {"-in", in_path, "-text", "-noout"};
  int result = pkeyTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
}

// Test -text_pub
TEST_F(PKeyTest, TextPub) {
  args_list_t args = {"-in", in_path, "-text_pub", "-noout"};
  int result = pkeyTool(args);
  ASSERT_EQ(kToolExitSuccess, result);
}

// -------------------- PKey Option Usage Error Tests --------------------------

class PKeyOptionUsageErrorsTest : public PKeyTest {
 protected:
  void TestOptionUsageErrors(const std::vector<std::string> &args) {
    args_list_t c_args;
    for (const auto &arg : args) {
      c_args.push_back(arg.c_str());
    }
    int result = pkeyTool(c_args);
    ASSERT_EQ(kToolExitFailure, result);
  }
};

// Test invalid format options
TEST_F(PKeyOptionUsageErrorsTest, InvalidFormatOptionsTest) {
  std::vector<std::vector<std::string>> testparams = {
      {"-in", in_path, "-inform", "INVALID"},
      {"-in", in_path, "-outform", "INVALID"},
  };
  for (const auto &args : testparams) {
    TestOptionUsageErrors(args);
  }
}

// Test that private key output files are created with restrictive permissions
#if !defined(OPENSSL_WINDOWS)
TEST_F(PKeyTest, PrivateKeyFilePermissions) {
  ASSERT_EQ(0, chmod(out_path, 0666));

  args_list_t args = {"-in", in_path, "-out", out_path};
  int result = pkeyTool(args);
  ASSERT_EQ(kToolExitSuccess, result);

  struct stat st;
  ASSERT_EQ(0, stat(out_path, &st));
  mode_t perms = st.st_mode & 0777;
  EXPECT_EQ(static_cast<mode_t>(perms), static_cast<mode_t>(0600))
      << "Private key file should be owner-only, got: 0" << std::oct << perms;
}

// -noout -text_pub writes only public components, even from a private key, so
// the output keeps the permissions the caller gave it.
TEST_F(PKeyTest, PublicTextFilePermissionsUnchanged) {
  ASSERT_EQ(0, chmod(out_path, 0666));

  args_list_t args = {"-in", in_path, "-noout", "-text_pub", "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, pkeyTool(args));

  struct stat st;
  ASSERT_EQ(0, stat(out_path, &st));
  mode_t perms = st.st_mode & 0777;
  EXPECT_EQ(static_cast<mode_t>(perms), static_cast<mode_t>(0666))
      << "Public-only output should keep its mode, got: 0" << std::oct << perms;
}

// The permission step runs before truncation, so a pre-existing file must still
// be replaced rather than left with a tail of its old contents.
TEST_F(PKeyTest, PrivateKeyOutputTruncatesExistingFile) {
  // '!' is outside the base64 alphabet, so it cannot come from the new key.
  const std::string filler(8192, '!');
  {
    ScopedFILE existing(fopen(out_path, "wb"));
    ASSERT_TRUE(existing);
    ASSERT_EQ(filler.size(),
              fwrite(filler.data(), 1, filler.size(), existing.get()));
  }

  args_list_t args = {"-in", in_path, "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, pkeyTool(args));

  std::string content = ReadFileToString(out_path);
  ASSERT_FALSE(content.empty());
  EXPECT_EQ(std::string::npos, content.find('!'))
      << "Output still holds bytes from the previous file";
  const std::string trailer = "-----\n";
  ASSERT_GE(content.size(), trailer.size());
  EXPECT_EQ(trailer, content.substr(content.size() - trailer.size()))
      << "Output does not end at the PEM trailer";
}

// -noout -text prints private components, so that output is still private.
TEST_F(PKeyTest, PrivateTextFilePermissions) {
  ASSERT_EQ(0, chmod(out_path, 0666));

  args_list_t args = {"-in", in_path, "-noout", "-text", "-out", out_path};
  ASSERT_EQ(kToolExitSuccess, pkeyTool(args));

  struct stat st;
  ASSERT_EQ(0, stat(out_path, &st));
  mode_t perms = st.st_mode & 0777;
  EXPECT_EQ(static_cast<mode_t>(perms), static_cast<mode_t>(0600))
      << "Private text output should be owner-only, got: 0" << std::oct
      << perms;
}
#endif

// These need no key, so they skip the PKeyTest fixture and its RSA key
// generation.
TEST(PKeyUsageTest, HelpListsPassin) {
  testing::internal::CaptureStderr();
  EXPECT_EQ(kToolExitSuccess, pkeyTool({"-help"}));
  std::string usage = testing::internal::GetCapturedStderr();
  EXPECT_NE(std::string::npos, usage.find("-passin")) << usage;
}

TEST(PKeyUsageTest, UnknownFlag) {
  testing::internal::CaptureStderr();
  EXPECT_EQ(kToolExitFailure, pkeyTool({"-in", "key.pem", "-bogus"}));
  std::string errors = testing::internal::GetCapturedStderr();
  EXPECT_NE(std::string::npos, errors.find("Unknown flag: -bogus")) << errors;
}

// ----------------------------- PKey -passin Tests ----------------------------

static const char kPKeyPassword[] = "testpassword";

// An EC P-256 key that OpenSSL 1.1.1w encrypted with `openssl pkcs8 -topk8
// -v2 aes-256-cbc -v2prf hmacWithSHA256 -passout pass:testpassword`.
// This is PBES2 with PBKDF2-HMAC-SHA256 and AES-256-CBC, as ACM
// export-certificate emits. |kPBES2SHA256Decrypted| is what OpenSSL 1.1.1w
// `pkey -passin pass:testpassword` writes for it.
static const char kPBES2SHA256Key[] =
    "-----BEGIN ENCRYPTED PRIVATE KEY-----\n"
    "MIHsMFcGCSqGSIb3DQEFDTBKMCkGCSqGSIb3DQEFDDAcBAjaLessb1Az6wICCAAw\n"
    "DAYIKoZIhvcNAgkFADAdBglghkgBZQMEASoEEN4IoWb6WqCmWwAbbbe3AukEgZDF\n"
    "UvfYzQ7TWsRK/0JmyF0BrmtuKG7WPj/RGl68Aiyh7GcpZO/KGfzkvKqZSIHLANF8\n"
    "nvGp1ZITr3H0nGf1NinzRGAWS91F+tVR7KUpEyif6FMjtyrOX66FFb3aXIH1mpxa\n"
    "FKD1FjVTL1GrRaIQGOzC4SMTlQUXIWo+8iY6twCCwbUwvJZ3z5pxQAyxDH3t9S0=\n"
    "-----END ENCRYPTED PRIVATE KEY-----\n";
static const char kPBES2SHA256Decrypted[] =
    "-----BEGIN PRIVATE KEY-----\n"
    "MIGHAgEAMBMGByqGSM49AgEGCCqGSM49AwEHBG0wawIBAQQg5Cb9R4M28ESedwq8\n"
    "ocnwZBgxGhWEoRw5J463An15ffShRANCAATIg6YZMUTGWNjAWm/PKAvOMaJkKTq2\n"
    "TyTE8b6/ESJQ/3/eo6/PTgqbf5xyInEoxEpIGlZulziiGi4EZK1Q92BB\n"
    "-----END PRIVATE KEY-----\n";

static bool FileExists(const char *path) {
  struct stat st;
  return stat(path, &st) == 0;
}

static bool WriteStringToFile(const char *path, const std::string &data) {
  ScopedFILE file(fopen(path, "wb"));
  return file && fwrite(data.data(), 1, data.size(), file.get()) == data.size();
}

// RunWithStdin runs |fn| with |stdin_contents| arriving on a pipe as its stdin.
// It returns what |fn| returned, or -1 if |fn| could not be run, and stores
// what |fn| wrote to stderr in |*errors|. A pass phrase prompt reads that
// stdin and never a terminal, so a test cannot block on one:
// AWSLC_CONSOLE_NO_TTY_DETECT does that for the tool's own prompt, and on
// POSIX |fn| also runs without a controlling terminal, which does the same for
// a reference OpenSSL that |fn| runs.
static int RunWithStdin(const std::function<int()> &fn,
                        const std::string &stdin_contents,
                        std::string *errors) {
  errors->clear();

  // Fill the pipe before running |fn|. The inputs are far smaller than a pipe
  // buffer, so this cannot block, and the reader sees EOF after them.
  int fds[2];
#if defined(OPENSSL_WINDOWS)
  if (_pipe(fds, 64 * 1024, _O_BINARY) != 0) {
#else
  if (pipe(fds) != 0) {
#endif
    ADD_FAILURE() << "failed to create a pipe for stdin";
    return -1;
  }
  ScopedFD reader(fds[0]);
  {
    ScopedFD writer(fds[1]);
    size_t written = 0;
    if (!WriteToFD(writer.get(), &written, stdin_contents.data(),
                   stdin_contents.size()) ||
        written != stdin_contents.size()) {
      ADD_FAILURE() << "failed to fill the pipe for stdin";
      return -1;
    }
  }

#if defined(OPENSSL_WINDOWS)
  // There is no fork, so redirect this process's stdin around the call.
  _putenv_s("AWSLC_CONSOLE_NO_TTY_DETECT", "1");
  ScopedFD saved_stdin(_dup(_fileno(stdin)));
  bool redirected = saved_stdin && _dup2(reader.get(), _fileno(stdin)) == 0;
  int result = -1;
  if (redirected) {
    clearerr(stdin);
    testing::internal::CaptureStderr();
    result = fn();
    *errors = testing::internal::GetCapturedStderr();
    redirected = _dup2(saved_stdin.get(), _fileno(stdin)) == 0;
    clearerr(stdin);
  }
  _putenv_s("AWSLC_CONSOLE_NO_TTY_DETECT", "");
  if (!redirected) {
    ADD_FAILURE() << "failed to redirect or restore stdin";
    return -1;
  }
  return result;
#else
  // Run |fn| in a child in a new session, which has no controlling terminal.
  // The child also keeps input that |fn| leaves unread out of this process's
  // |stdin| buffer.
  char err_path[PATH_MAX];
  if (createTempFILEpath(err_path) == 0) {
    ADD_FAILURE() << "failed to create a file for stderr";
    return -1;
  }
  ScopedFD err_fd(open(err_path, O_WRONLY | O_TRUNC));
  ScopedFD null_out(open("/dev/null", O_WRONLY));
  if (!err_fd || !null_out) {
    ADD_FAILURE() << "failed to open the child's output";
    RemoveFile(err_path);
    return -1;
  }

  // Do not let the child flush output that the parent buffered.
  fflush(stdout);
  fflush(stderr);
  pid_t pid = fork();
  if (pid < 0) {
    ADD_FAILURE() << "fork failed";
    RemoveFile(err_path);
    return -1;
  }
  if (pid == 0) {
    if (setsid() < 0 || setenv("AWSLC_CONSOLE_NO_TTY_DETECT", "1", 1) != 0 ||
        dup2(reader.get(), STDIN_FILENO) < 0 ||
        dup2(null_out.get(), STDOUT_FILENO) < 0 ||
        dup2(err_fd.get(), STDERR_FILENO) < 0) {
      _exit(255);
    }
    clearerr(stdin);
    int ret = fn();
    fflush(stdout);
    fflush(stderr);
    _exit(ret);
  }
  reader.reset();

  int status = 0;
  pid_t waited;
  do {
    waited = waitpid(pid, &status, 0);
  } while (waited < 0 && errno == EINTR);
  *errors = ReadFileToString(err_path);
  RemoveFile(err_path);
  if (waited != pid || !WIFEXITED(status) || WEXITSTATUS(status) == 255) {
    ADD_FAILURE() << "failed to run the child: " << *errors;
    return -1;
  }
  return WEXITSTATUS(status);
#endif
}

// Writes one RSA key encrypted as PKCS#8 and in the traditional (RFC 1423)
// form, both with |kPKeyPassword|, plus the unencrypted key.
class PKeyPassinTest : public ::testing::Test {
 protected:
  // RSA key generation is slow under Valgrind, so the tests share one key.
  static void SetUpTestSuite() { shared_key = CreateTestKey(2048); }

  static void TearDownTestSuite() {
    EVP_PKEY_free(shared_key);
    shared_key = nullptr;
  }

  void SetUp() override {
    for (char *path : {pkcs8_path, traditional_path, plain_path, vector_path,
                       pass_path, out_path, pkcs8_out_path}) {
      ASSERT_GT(createTempFILEpath(path), 0u);
    }

    ASSERT_TRUE(shared_key);
    pkey = bssl::UpRef(shared_key);
    {
      ScopedFILE file(fopen(plain_path, "wb"));
      ASSERT_TRUE(file);
      ASSERT_TRUE(PEM_write_PrivateKey(file.get(), pkey.get(), nullptr, nullptr,
                                       0, nullptr, nullptr));
    }
    // pkey writes an unencrypted key as the same unencrypted PKCS#8 PEM.
    expected = ReadFileToString(plain_path);
    ASSERT_EQ(0u, expected.rfind(PRIVATE_KEY_BEGIN, 0));
    {
      ScopedFILE file(fopen(pkcs8_path, "wb"));
      ASSERT_TRUE(file);
      ASSERT_TRUE(PEM_write_PKCS8PrivateKey(
          file.get(), pkey.get(), EVP_aes_256_cbc(), kPKeyPassword,
          strlen(kPKeyPassword), nullptr, nullptr));
    }
    {
      ScopedFILE file(fopen(traditional_path, "wb"));
      ASSERT_TRUE(file);
      ASSERT_TRUE(PEM_write_RSAPrivateKey(
          file.get(), EVP_PKEY_get0_RSA(pkey.get()), EVP_aes_256_cbc(),
          reinterpret_cast<const uint8_t *>(kPKeyPassword),
          strlen(kPKeyPassword), nullptr, nullptr));
    }
    ASSERT_NE(
        std::string::npos,
        ReadFileToString(traditional_path).find("Proc-Type: 4,ENCRYPTED"));
    ASSERT_TRUE(WriteStringToFile(vector_path, kPBES2SHA256Key));
    ASSERT_TRUE(
        WriteStringToFile(pass_path, std::string(kPKeyPassword) + "\n"));
  }

  void TearDown() override {
    for (const char *path :
         {pkcs8_path, traditional_path, plain_path, vector_path, pass_path,
          out_path, pkcs8_out_path}) {
      RemoveFile(path);
    }
  }

  // Runs `pkcs8 -topk8 -nocrypt`, the existing way to decrypt a key to
  // unencrypted PKCS#8, and returns its output.
  std::string DecryptWithPKCS8(const char *key_path) {
    RemoveFile(pkcs8_out_path);
    args_list_t args = {"-topk8",  "-nocrypt", "-in",  key_path,
                        "-passin", pass_arg,   "-out", pkcs8_out_path};
    EXPECT_EQ(kToolExitSuccess, pkcs8Tool(args));
    return ReadFileToString(pkcs8_out_path);
  }

  char pkcs8_path[PATH_MAX] = {};
  char traditional_path[PATH_MAX] = {};
  char plain_path[PATH_MAX] = {};
  char vector_path[PATH_MAX] = {};
  char pass_path[PATH_MAX] = {};
  char out_path[PATH_MAX] = {};
  char pkcs8_out_path[PATH_MAX] = {};
  static EVP_PKEY *shared_key;
  bssl::UniquePtr<EVP_PKEY> pkey;
  std::string expected;
  const std::string pass_arg = std::string("pass:") + kPKeyPassword;
};

EVP_PKEY *PKeyPassinTest::shared_key = nullptr;

// Both encrypted forms decrypt to unencrypted PKCS#8, byte-identical to the
// `pkcs8 -topk8 -nocrypt -passin` output for the same key.
TEST_F(PKeyPassinTest, DecryptsToUnencryptedPKCS8) {
  for (const char *key_path : {pkcs8_path, traditional_path}) {
    SCOPED_TRACE(key_path);
    RemoveFile(out_path);
    ASSERT_EQ(kToolExitSuccess, pkeyTool({"-in", key_path, "-passin", pass_arg,
                                          "-out", out_path}));
    std::string output = ReadFileToString(out_path);
    EXPECT_EQ(expected, output);
    EXPECT_EQ(DecryptWithPKCS8(key_path), output);
  }
}

TEST_F(PKeyPassinTest, DecryptsPBES2HmacSHA256) {
  ASSERT_EQ(kToolExitSuccess, pkeyTool({"-in", vector_path, "-passin", pass_arg,
                                        "-out", out_path}));
  std::string output = ReadFileToString(out_path);
  EXPECT_EQ(kPBES2SHA256Decrypted, output);
  EXPECT_EQ(DecryptWithPKCS8(vector_path), output);
}

TEST_F(PKeyPassinTest, PasswordSources) {
  static const char kEnvName[] = "AWSLC_TEST_PKEY_PASSIN";
#if defined(OPENSSL_WINDOWS)
  _putenv_s(kEnvName, kPKeyPassword);
#else
  setenv(kEnvName, kPKeyPassword, 1);
#endif
  std::vector<std::string> sources = {std::string("file:") + pass_path,
                                      std::string("env:") + kEnvName};
  for (const std::string &source : sources) {
    SCOPED_TRACE(source);
    RemoveFile(out_path);
    EXPECT_EQ(kToolExitSuccess, pkeyTool({"-in", pkcs8_path, "-passin", source,
                                          "-out", out_path}));
    EXPECT_EQ(expected, ReadFileToString(out_path));
  }
#if defined(OPENSSL_WINDOWS)
  _putenv_s(kEnvName, "");
#else
  unsetenv(kEnvName);

  ScopedFD fd(open(pass_path, O_RDONLY));
  ASSERT_TRUE(fd);
  RemoveFile(out_path);
  EXPECT_EQ(kToolExitSuccess,
            pkeyTool({"-in", pkcs8_path, "-passin",
                      "fd:" + std::to_string(fd.get()), "-out", out_path}));
  EXPECT_EQ(expected, ReadFileToString(out_path));
#endif
}

// A wrong pass phrase fails before the output is opened, so it neither
// creates nor truncates the output file.
TEST_F(PKeyPassinTest, WrongPassphrase) {
  for (const char *key_path : {pkcs8_path, traditional_path, vector_path}) {
    SCOPED_TRACE(key_path);
    RemoveFile(out_path);
    testing::internal::CaptureStderr();
    EXPECT_EQ(kToolExitFailure, pkeyTool({"-in", key_path, "-passin",
                                          "pass:wrong", "-out", out_path}));
    std::string errors = testing::internal::GetCapturedStderr();
    EXPECT_NE(std::string::npos, errors.find("error reading private key"))
        << errors;
    EXPECT_FALSE(FileExists(out_path));

    ASSERT_TRUE(WriteStringToFile(out_path, "keep"));
    EXPECT_EQ(kToolExitFailure, pkeyTool({"-in", key_path, "-passin",
                                          "pass:wrong", "-out", out_path}));
    EXPECT_EQ("keep", ReadFileToString(out_path));
  }
}

TEST_F(PKeyPassinTest, InvalidPassinSource) {
  RemoveFile(out_path);
  EXPECT_EQ(kToolExitFailure, pkeyTool({"-in", pkcs8_path, "-passin",
                                        kPKeyPassword, "-out", out_path}));
  EXPECT_FALSE(FileExists(out_path));
}

// Like OpenSSL 1.1.1, the last -passin is used.
TEST_F(PKeyPassinTest, LastPassinWins) {
  EXPECT_EQ(kToolExitSuccess,
            pkeyTool({"-in", pkcs8_path, "-noout", "-passin", "invalid-source",
                      "-passin", pass_arg}));
  EXPECT_EQ(kToolExitFailure, pkeyTool({"-in", pkcs8_path, "-noout", "-passin",
                                        pass_arg, "-passin", "pass:wrong"}));
}

// -passin does not change the output for keys that need no pass phrase.
TEST_F(PKeyPassinTest, UnencryptedKeyIgnoresPassin) {
  char der_path[PATH_MAX], pub_path[PATH_MAX], no_passin_path[PATH_MAX];
  ASSERT_GT(createTempFILEpath(der_path), 0u);
  ASSERT_GT(createTempFILEpath(pub_path), 0u);
  ASSERT_GT(createTempFILEpath(no_passin_path), 0u);
  {
    ScopedFILE der(fopen(der_path, "wb"));
    ASSERT_TRUE(der);
    ASSERT_TRUE(i2d_PrivateKey_fp(der.get(), pkey.get()));
    ScopedFILE pub(fopen(pub_path, "wb"));
    ASSERT_TRUE(pub);
    ASSERT_TRUE(PEM_write_PUBKEY(pub.get(), pkey.get()));
  }

  std::vector<args_list_t> cases = {
      {"-in", plain_path},
      {"-in", plain_path, "-outform", "DER"},
      {"-in", plain_path, "-pubout"},
      {"-in", plain_path, "-text", "-noout"},
      {"-in", der_path, "-inform", "DER"},
      {"-in", pub_path, "-pubin"},
  };
  for (const args_list_t &base : cases) {
    SCOPED_TRACE(base[1] + (base.size() > 2 ? " " + base[2] : ""));
    args_list_t without = base, with = base;
    without.insert(without.end(), {"-out", no_passin_path});
    with.insert(with.end(), {"-passin", pass_arg, "-out", out_path});
    ASSERT_EQ(kToolExitSuccess, pkeyTool(without));
    ASSERT_EQ(kToolExitSuccess, pkeyTool(with));
    std::string output = ReadFileToString(out_path);
    EXPECT_FALSE(output.empty());
    EXPECT_EQ(ReadFileToString(no_passin_path), output);
  }
  // The default output re-encodes the unencrypted PKCS#8 input unchanged.
  ASSERT_EQ(kToolExitSuccess, pkeyTool({"-in", plain_path, "-passin", pass_arg,
                                        "-out", out_path}));
  EXPECT_EQ(expected, ReadFileToString(out_path));

  RemoveFile(der_path);
  RemoveFile(pub_path);
  RemoveFile(no_passin_path);
}

// Stdin is a pipe in scripts such as `... | openssl pkey -passin pass:...`,
// so the key must be read without seeking.
TEST_F(PKeyPassinTest, EncryptedKeyFromPipe) {
  struct Case {
    const char *key_path;
    std::string suffix;
    std::string expected_output;
  };
  std::vector<Case> cases = {
      {pkcs8_path, "", expected},
      {traditional_path, "", expected},
      {vector_path, "", kPBES2SHA256Decrypted},
#if !defined(OPENSSL_WINDOWS)
      // Text after the PEM block, such as the NUL from `jq --raw-output0`, is
      // ignored. On Windows |RunWithStdin| runs the tool in this process,
      // where the unread NUL would stay buffered in |stdin|.
      {vector_path, std::string(1, '\0'), kPBES2SHA256Decrypted},
#endif
  };
  for (const Case &c : cases) {
    SCOPED_TRACE(std::string(c.key_path) + " suffix size " +
                 std::to_string(c.suffix.size()));
    RemoveFile(out_path);
    std::string errors;
    EXPECT_EQ(
        kToolExitSuccess,
        RunWithStdin(
            [&] { return pkeyTool({"-passin", pass_arg, "-out", out_path}); },
            ReadFileToString(c.key_path) + c.suffix, &errors))
        << errors;
    EXPECT_EQ(c.expected_output, ReadFileToString(out_path));
  }

  // -passin stdin reads the pass phrase from stdin when the key is a file.
  RemoveFile(out_path);
  std::string errors;
  EXPECT_EQ(kToolExitSuccess,
            RunWithStdin(
                [&] {
                  return pkeyTool({"-in", pkcs8_path, "-passin", "stdin",
                                   "-out", out_path});
                },
                std::string(kPKeyPassword) + "\n", &errors))
      << errors;
  EXPECT_EQ(expected, ReadFileToString(out_path));
}

// Like OpenSSL 1.1.1, an omitted or empty -passin prompts for the pass phrase.
// With no terminal to prompt at, as in a script, the prompt reads stdin, after
// the key when the key is piped in too.
TEST_F(PKeyPassinTest, PromptsWithoutPassin) {
  const std::string answer = std::string(kPKeyPassword) + "\n";
  struct Case {
    const char *name;
    args_list_t args;
    std::string input;
  };
  std::vector<Case> cases = {
      {"PKCS#8 file", {"-in", pkcs8_path}, answer},
      {"traditional file", {"-in", traditional_path}, answer},
      {"empty -passin", {"-in", pkcs8_path, "-passin", "pass:"}, answer},
      {"PKCS#8 pipe", {}, ReadFileToString(pkcs8_path) + answer},
      {"traditional pipe, empty -passin",
       {"-passin", "pass:"},
       ReadFileToString(traditional_path) + answer},
  };
  for (Case &c : cases) {
    SCOPED_TRACE(c.name);
    RemoveFile(out_path);
    c.args.insert(c.args.end(), {"-out", out_path});
    std::string errors;
    EXPECT_EQ(kToolExitSuccess,
              RunWithStdin([&] { return pkeyTool(c.args); }, c.input, &errors))
        << errors;
    EXPECT_EQ(expected, ReadFileToString(out_path));
  }

  // A wrong answer, or stdin ending before the prompt is answered, fails
  // without creating the output file.
  for (const std::string &input : {std::string("wrong\n"), std::string()}) {
    SCOPED_TRACE(input.empty() ? "EOF at the prompt" : "wrong pass phrase");
    RemoveFile(out_path);
    std::string errors;
    EXPECT_EQ(
        kToolExitFailure,
        RunWithStdin(
            [&] { return pkeyTool({"-in", pkcs8_path, "-out", out_path}); },
            input, &errors));
    EXPECT_FALSE(FileExists(out_path));
  }
}

// -------------------- PKey OpenSSL Comparison Tests --------------------------

// Comparison tests cannot run without set up of environment variables:
// AWSLC_TOOL_PATH and OPENSSL_TOOL_PATH.

class PKeyComparisonTest : public ::testing::Test {
 protected:
  static std::string ReadFileCommand(const char *path) {
#if defined(OPENSSL_WINDOWS)
    return "type " + ShellEscape(path);
#else
    return "cat " + ShellEscape(path);
#endif
  }

  // Helper method to normalize key headers by removing algorithm prefixes
  // (e.g., "RSA Private-Key:" -> "Private-Key:")
  void normalizeKeyHeader(std::string &str, const std::string &keyType) {
    size_t pos = str.find(keyType + "-Key:");
    if (pos != std::string::npos && pos > 0) {
      size_t prefixStart = 0;
      str.erase(prefixStart, pos - prefixStart);
    }
  }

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
    ASSERT_GT(createTempFILEpath(der_key_path), 0u);

    // Create and save a private key
    pkey.reset(CreateTestKey(2048));
    ASSERT_TRUE(pkey);

    ScopedFILE in_file(fopen(in_path, "wb"));
    ASSERT_TRUE(in_file);
    ASSERT_TRUE(PEM_write_PrivateKey(in_file.get(), pkey.get(), nullptr,
                                     nullptr, 0, nullptr, nullptr));

    // Create a DER format key
    ScopedFILE der_file(fopen(der_key_path, "wb"));
    ASSERT_TRUE(der_file);
    ASSERT_TRUE(i2d_PrivateKey_fp(der_file.get(), pkey.get()));
  }

  void TearDown() override {
    if (tool_executable_path != nullptr && openssl_executable_path != nullptr) {
      RemoveFile(in_path);
      RemoveFile(out_path_tool);
      RemoveFile(out_path_openssl);
      RemoveFile(der_key_path);
    }
  }

  char in_path[PATH_MAX];
  char out_path_tool[PATH_MAX];
  char out_path_openssl[PATH_MAX];
  char der_key_path[PATH_MAX];
  bssl::UniquePtr<EVP_PKEY> pkey;
  const char *tool_executable_path;
  const char *openssl_executable_path;
  std::string tool_output_str;
  std::string openssl_output_str;
};

// Test against OpenSSL output "openssl pkey -in file -text -noout"
TEST_F(PKeyComparisonTest, Text) {
  std::string tool_command = ShellEscape(tool_executable_path) + " pkey -in " +
                             ShellEscape(in_path) + " -text -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " pkey -in " + ShellEscape(in_path) +
                                " -text -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // OpenSSL versions may have slight formatting differences, so we remove
  // whitespace for comparison
  tool_output_str.erase(
      remove_if(tool_output_str.begin(), tool_output_str.end(), isspace),
      tool_output_str.end());
  openssl_output_str.erase(
      remove_if(openssl_output_str.begin(), openssl_output_str.end(), isspace),
      openssl_output_str.end());

  // Normalize algorithm prefixes before "Private-Key:"
  normalizeKeyHeader(tool_output_str, "Private");
  normalizeKeyHeader(openssl_output_str, "Private");

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test against OpenSSL output "openssl pkey -in file -text_pub -noout"
TEST_F(PKeyComparisonTest, TextPub) {
  std::string tool_command = ShellEscape(tool_executable_path) + " pkey -in " +
                             ShellEscape(in_path) + " -text_pub -noout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " pkey -in " + ShellEscape(in_path) +
                                " -text_pub -noout > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // OpenSSL versions may have slight formatting differences, so we remove
  // whitespace for comparison
  tool_output_str.erase(
      remove_if(tool_output_str.begin(), tool_output_str.end(), isspace),
      tool_output_str.end());
  openssl_output_str.erase(
      remove_if(openssl_output_str.begin(), openssl_output_str.end(), isspace),
      openssl_output_str.end());

  // Normalize algorithm prefixes before "Public-Key:"
  normalizeKeyHeader(tool_output_str, "Public");
  normalizeKeyHeader(openssl_output_str, "Public");

  ASSERT_EQ(tool_output_str, openssl_output_str);
}

// Test against OpenSSL output "openssl pkey -in file -pubout"
TEST_F(PKeyComparisonTest, Pubout) {
  std::string tool_command = ShellEscape(tool_executable_path) + " pkey -in " +
                             ShellEscape(in_path) + " -pubout > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " pkey -in " + ShellEscape(in_path) +
                                " -pubout > " + ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Check that both outputs contain the public key header
  const std::string PUB_KEY_BEGIN = "-----BEGIN PUBLIC KEY-----";
  const std::string PUB_KEY_END = "-----END PUBLIC KEY-----";

  ASSERT_NE(tool_output_str.find(PUB_KEY_BEGIN), std::string::npos);
  ASSERT_NE(tool_output_str.find(PUB_KEY_END), std::string::npos);
  ASSERT_NE(openssl_output_str.find(PUB_KEY_BEGIN), std::string::npos);
  ASSERT_NE(openssl_output_str.find(PUB_KEY_END), std::string::npos);
}

// Test against OpenSSL output "openssl pkey -in file -inform DER"
TEST_F(PKeyComparisonTest, InformDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " pkey -in " +
                             ShellEscape(der_key_path) + " -inform DER > " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " pkey -in " + ShellEscape(der_key_path) +
                                " -inform DER > " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Check that both outputs contain the private key header
  const std::string PRIV_KEY_BEGIN = "-----BEGIN PRIVATE KEY-----";
  const std::string PRIV_KEY_END = "-----END PRIVATE KEY-----";

  ASSERT_NE(tool_output_str.find(PRIV_KEY_BEGIN), std::string::npos);
  ASSERT_NE(tool_output_str.find(PRIV_KEY_END), std::string::npos);
  ASSERT_NE(openssl_output_str.find(PRIV_KEY_BEGIN), std::string::npos);
  ASSERT_NE(openssl_output_str.find(PRIV_KEY_END), std::string::npos);
}

// Test against OpenSSL output "openssl pkey -in file -outform DER"
TEST_F(PKeyComparisonTest, OutformDER) {
  std::string tool_command = ShellEscape(tool_executable_path) + " pkey -in " +
                             ShellEscape(in_path) + " -outform DER -out " +
                             ShellEscape(out_path_tool);
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " pkey -in " + ShellEscape(in_path) +
                                " -outform DER -out " +
                                ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);
}

// Test against OpenSSL output "openssl pkey -in file -pubin -pubout"
TEST_F(PKeyComparisonTest, PubinPubout) {
  // First create a public key file
  std::string create_pubkey_cmd = ShellEscape(tool_executable_path) +
                                  " pkey -in " + ShellEscape(in_path) +
                                  " -pubout -out " + ShellEscape(out_path_tool);
  ASSERT_EQ(system(create_pubkey_cmd.c_str()), 0);

  // Then test reading it with -pubin
  std::string tool_command = ShellEscape(tool_executable_path) + " pkey -in " +
                             ShellEscape(out_path_tool) + " -pubin > " +
                             ShellEscape(out_path_tool) + ".new";
  std::string openssl_command = ShellEscape(openssl_executable_path) +
                                " pkey -in " + ShellEscape(out_path_tool) +
                                " -pubin > " + ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command,
                              (std::string(out_path_tool) + ".new").c_str(),
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Check that both outputs contain the public key header
  const std::string PUB_KEY_BEGIN = "-----BEGIN PUBLIC KEY-----";
  const std::string PUB_KEY_END = "-----END PUBLIC KEY-----";

  ASSERT_NE(tool_output_str.find(PUB_KEY_BEGIN), std::string::npos);
  ASSERT_NE(tool_output_str.find(PUB_KEY_END), std::string::npos);
  ASSERT_NE(openssl_output_str.find(PUB_KEY_BEGIN), std::string::npos);
  ASSERT_NE(openssl_output_str.find(PUB_KEY_END), std::string::npos);

  // Clean up the extra file
  RemoveFile((std::string(out_path_tool) + ".new").c_str());
}

TEST_F(PKeyComparisonTest, Stdin) {
  const std::string pipe = ReadFileCommand(in_path) + " | ";
  std::string tool_command = pipe + ShellEscape(tool_executable_path) +
                             " pkey > " + ShellEscape(out_path_tool);
  std::string openssl_command = pipe + ShellEscape(openssl_executable_path) +
                                " pkey > " + ShellEscape(out_path_openssl);

  RunCommandsAndCompareOutput(tool_command, openssl_command, out_path_tool,
                              out_path_openssl, tool_output_str,
                              openssl_output_str);

  // Check that both outputs contain the private key header
  const std::string PRIV_KEY_BEGIN = "-----BEGIN PRIVATE KEY-----";
  const std::string PRIV_KEY_END = "-----END PRIVATE KEY-----";

  ASSERT_NE(tool_output_str.find(PRIV_KEY_BEGIN), std::string::npos);
  ASSERT_NE(tool_output_str.find(PRIV_KEY_END), std::string::npos);
  ASSERT_NE(openssl_output_str.find(PRIV_KEY_BEGIN), std::string::npos);
  ASSERT_NE(openssl_output_str.find(PRIV_KEY_END), std::string::npos);
}

// ---------------- PKey -passin OpenSSL Comparison Tests ----------------------

// Encrypts the fixture key with the reference OpenSSL both as ACM
// export-certificate does (PBES2 with PBKDF2-HMAC-SHA256 and AES-256-CBC) and
// in the traditional encrypted PEM form.
class PKeyPassinComparisonTest : public PKeyComparisonTest {
 protected:
  void SetUp() override {
    PKeyComparisonTest::SetUp();
    if (IsSkipped() || HasFatalFailure()) {
      return;
    }
    for (char *path :
         {pbes2_path, traditional_path, pass_path, pkcs8_out_path, err_path}) {
      ASSERT_GT(createTempFILEpath(path), 0u);
    }
    ASSERT_TRUE(
        WriteStringToFile(pass_path, std::string(kPKeyPassword) + "\n"));
    openssl = ShellEscape(openssl_executable_path);
    tool = ShellEscape(tool_executable_path);
    ASSERT_EQ(0,
              ExecuteCommandExitCode(
                  openssl +
                  " pkcs8 -topk8 -v2 aes-256-cbc -v2prf hmacWithSHA256 -in " +
                  ShellEscape(in_path) + " -out " + ShellEscape(pbes2_path) +
                  " -passout " + pass_arg));
    ASSERT_EQ(0, ExecuteCommandExitCode(
                     openssl + " pkey -traditional -aes256 -in " +
                     ShellEscape(in_path) + " -out " +
                     ShellEscape(traditional_path) + " -passout " + pass_arg));
    ASSERT_EQ(
        0u, ReadFileToString(pbes2_path).rfind(ENCRYPTED_PRIVATE_KEY_BEGIN, 0));
    ASSERT_NE(
        std::string::npos,
        ReadFileToString(traditional_path).find("Proc-Type: 4,ENCRYPTED"));
  }

  void TearDown() override {
    for (const char *path :
         {pbes2_path, traditional_path, pass_path, pkcs8_out_path, err_path}) {
      RemoveFile(path);
    }
    PKeyComparisonTest::TearDown();
  }

  // Runs `<prefix><exe> pkey <args> -out <file>` with both tools and expects
  // both to succeed with the same unencrypted PKCS#8 output.
  void ExpectSameDecryption(const std::string &prefix,
                            const std::string &args) {
    SCOPED_TRACE(prefix + "pkey " + args);
    RemoveFile(out_path_tool);
    RemoveFile(out_path_openssl);
    ASSERT_NO_FATAL_FAILURE(RunCommandsAndCompareOutput(
        prefix + tool + " pkey " + args + " -out " + ShellEscape(out_path_tool),
        prefix + openssl + " pkey " + args + " -out " +
            ShellEscape(out_path_openssl),
        out_path_tool, out_path_openssl, tool_output_str, openssl_output_str));
    EXPECT_EQ(openssl_output_str, tool_output_str);
    EXPECT_EQ(0u, tool_output_str.rfind(PRIVATE_KEY_BEGIN, 0));
  }

  // Returns the output of `<exe> pkcs8 -topk8 -nocrypt -passin` for |key|.
  // It is read in text mode, like |RunCommandsAndCompareOutput| output, since
  // OpenSSL writes CRLF line endings on Windows.
  std::string PKCS8Decrypt(const std::string &exe, const char *key) {
    RemoveFile(pkcs8_out_path);
    EXPECT_EQ(0,
              ExecuteCommandExitCode(exe + " pkcs8 -topk8 -nocrypt -in " +
                                     ShellEscape(key) + " -passin " + pass_arg +
                                     " -out " + ShellEscape(pkcs8_out_path)));
    std::ifstream output(pkcs8_out_path);
    return std::string(std::istreambuf_iterator<char>(output),
                       std::istreambuf_iterator<char>());
  }

  char pbes2_path[PATH_MAX] = {};
  char traditional_path[PATH_MAX] = {};
  char pass_path[PATH_MAX] = {};
  char pkcs8_out_path[PATH_MAX] = {};
  char err_path[PATH_MAX] = {};
  std::string openssl, tool;
  const std::string pass_arg = std::string("pass:") + kPKeyPassword;
};

// The output matches the reference `pkey -passin` and both tools'
// `pkcs8 -topk8 -nocrypt -passin` output for the same key.
TEST_F(PKeyPassinComparisonTest, DecryptsFile) {
  for (const char *key : {pbes2_path, traditional_path}) {
    SCOPED_TRACE(key);
    ASSERT_NO_FATAL_FAILURE(ExpectSameDecryption(
        "", "-in " + ShellEscape(key) + " -passin " + pass_arg));
    EXPECT_EQ(PKCS8Decrypt(tool, key), tool_output_str);
    EXPECT_EQ(PKCS8Decrypt(openssl, key), tool_output_str);
    // The decrypted key re-encodes to the original unencrypted PKCS#8 PEM.
    EXPECT_EQ(ReadFileToString(in_path), tool_output_str);
  }
}

// Stdin cannot be rewound when it is a pipe, as in
// `aws acm export-certificate ... | jq -r .PrivateKey | openssl pkey ...`.
TEST_F(PKeyPassinComparisonTest, DecryptsPipe) {
  for (const char *key : {pbes2_path, traditional_path}) {
    SCOPED_TRACE(key);
    const std::string read_key = ReadFileCommand(key);
    ASSERT_NO_FATAL_FAILURE(
        ExpectSameDecryption(read_key + " | ", "-passin " + pass_arg));
#if !defined(OPENSSL_WINDOWS)
    ASSERT_NO_FATAL_FAILURE(
        ExpectSameDecryption(read_key + " | cat | ", "-passin " + pass_arg));
    // `jq --raw-output0` ends its output with a NUL after the PEM block.
    ASSERT_NO_FATAL_FAILURE(ExpectSameDecryption(
        "{ " + read_key + "; printf '\\000'; } | ", "-passin " + pass_arg));
#endif
  }
}

TEST_F(PKeyPassinComparisonTest, PasswordSources) {
  static const char kEnvName[] = "AWSLC_TEST_PKEY_PASSIN";
#if defined(OPENSSL_WINDOWS)
  _putenv_s(kEnvName, kPKeyPassword);
#else
  setenv(kEnvName, kPKeyPassword, 1);
#endif
  const std::string in = "-in " + ShellEscape(pbes2_path) + " -passin ";
  const std::string pass_file = ShellEscape(pass_path);
  std::vector<std::string> cases = {
      in + "file:" + pass_file,
      in + "env:" + kEnvName,
      in + "stdin < " + pass_file,
#if !defined(OPENSSL_WINDOWS)
      in + "fd:3 3< " + pass_file,
#endif
  };
  for (const std::string &args : cases) {
    ASSERT_NO_FATAL_FAILURE(ExpectSameDecryption("", args));
  }
#if defined(OPENSSL_WINDOWS)
  _putenv_s(kEnvName, "");
#else
  unsetenv(kEnvName);
#endif
}

// Both fail with the same status. Unlike OpenSSL, which has already created an
// empty output file at that point, AWS-LC does not create one.
TEST_F(PKeyPassinComparisonTest, WrongPassphrase) {
  for (const char *key : {pbes2_path, traditional_path}) {
    SCOPED_TRACE(key);
    RemoveFile(out_path_tool);
    RemoveFile(out_path_openssl);
    const std::string args =
        " pkey -in " + ShellEscape(key) + " -passin pass:wrong -out ";
    const std::string openssl_err = std::string(err_path) + ".openssl";
    int tool_status =
        ExecuteCommandExitCode(tool + args + ShellEscape(out_path_tool) +
                               " 2> " + ShellEscape(err_path));
    int openssl_status =
        ExecuteCommandExitCode(openssl + args + ShellEscape(out_path_openssl) +
                               " 2> " + ShellEscape(openssl_err));
    RemoveFile(openssl_err.c_str());
    EXPECT_NE(0, tool_status);
    EXPECT_EQ(openssl_status, tool_status);
    EXPECT_FALSE(FileExists(out_path_tool));
    EXPECT_EQ("", ReadFileToString(out_path_openssl));
    std::string errors = ReadFileToString(err_path);
    EXPECT_NE(std::string::npos, errors.find("error reading private key"))
        << errors;
  }
}

TEST_F(PKeyPassinComparisonTest, UnencryptedKey) {
  ASSERT_NO_FATAL_FAILURE(ExpectSameDecryption(
      "", "-in " + ShellEscape(in_path) + " -passin " + pass_arg));
  const std::string with_passin = tool_output_str;
  ASSERT_NO_FATAL_FAILURE(
      ExpectSameDecryption("", "-in " + ShellEscape(in_path)));
  EXPECT_EQ(tool_output_str, with_passin);
}

#if !defined(OPENSSL_WINDOWS)
// Without a controlling terminal, the pass phrase prompt reads from stdin.
TEST_F(PKeyPassinComparisonTest, PromptWithoutTerminal) {
  auto run = [&](const std::string &exe, const std::string &args,
                 const char *out, const std::string &input) {
    RemoveFile(out);
    const std::string command =
        exe + " pkey" + args + " -out " + ShellEscape(out);
    std::string errors;
    return RunWithStdin([&] { return ExecuteCommandExitCode(command); }, input,
                        &errors);
  };
  for (const char *key : {pbes2_path, traditional_path}) {
    SCOPED_TRACE(key);
    const std::string in = " -in " + ShellEscape(key);

    const std::string answer = std::string(kPKeyPassword) + "\n";
    EXPECT_EQ(0, run(tool, in, out_path_tool, answer));
    EXPECT_EQ(0, run(openssl, in, out_path_openssl, answer));
    EXPECT_EQ(ReadFileToString(in_path), ReadFileToString(out_path_tool));
    EXPECT_EQ(ReadFileToString(out_path_openssl),
              ReadFileToString(out_path_tool));

    for (bool piped : {false, true}) {
      SCOPED_TRACE(piped ? "key on stdin" : "key as -in");
      const std::string args = piped ? "" : in;
      const std::string input = piped ? ReadFileToString(key) : "";
      int tool_status = run(tool, args, out_path_tool, input);
      EXPECT_NE(0, tool_status);
      EXPECT_EQ(run(openssl, args, out_path_openssl, input), tool_status);
      EXPECT_FALSE(FileExists(out_path_tool));
    }
  }

  // Only an empty-password key distinguishes EOF from a blank line.
  ASSERT_EQ(0, ExecuteCommandExitCode(
                   openssl + " pkcs8 -topk8 -in " + ShellEscape(in_path) +
                   " -passout pass: -out " + ShellEscape(pbes2_path)));
  const std::string args = " -in " + ShellEscape(pbes2_path) + " -passin pass:";
  const std::string expected = ReadFileToString(in_path);
  ASSERT_EQ(0, run(tool, args, out_path_tool, "\n"));
  EXPECT_EQ(expected, ReadFileToString(out_path_tool));
  EXPECT_EQ(kToolExitFailure, run(tool, args, out_path_tool, ""));
  EXPECT_FALSE(FileExists(out_path_tool));

  for (const char *input : {"\n", ""}) {
    SCOPED_TRACE(*input ? "blank line" : "EOF");
    ASSERT_EQ(0, run(openssl, args, out_path_openssl, input));
    EXPECT_EQ(expected, ReadFileToString(out_path_openssl));
  }
}
#endif  // !OPENSSL_WINDOWS
