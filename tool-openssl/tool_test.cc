// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <gtest/gtest.h>
#include <climits>
#include <cstdlib>
#include <cstring>
#include <string>
#include "../crypto/test/test_util.h"
#include "internal.h"
#include "test_util.h"

// Executable-level tests for cipher-name-as-command dispatch (tool.cc).
// These invoke the openssl binary and require AWSLC_TOOL_PATH.

class CipherAliasTest : public ::testing::Test {
 protected:
  void SetUp() override {
    tool_path = getenv("AWSLC_TOOL_PATH");
    if (tool_path == nullptr) {
      GTEST_SKIP() << "AWSLC_TOOL_PATH not set";
    }
    ASSERT_GT(createTempFILEpath(in_path), 0u);
    ASSERT_GT(createTempFILEpath(out_path1), 0u);
    ASSERT_GT(createTempFILEpath(out_path2), 0u);

    ScopedFILE f(fopen(in_path, "wb"));
    ASSERT_TRUE(f);
    const char *data = "Test data for cipher alias dispatch testing.";
    fwrite(data, 1, strlen(data), f.get());
  }

  void TearDown() override {
    if (tool_path != nullptr) {
      RemoveFile(in_path);
      RemoveFile(out_path1);
      RemoveFile(out_path2);
    }
  }

  const char *tool_path;
  char in_path[PATH_MAX];
  char out_path1[PATH_MAX];
  char out_path2[PATH_MAX];
};

TEST_F(CipherAliasTest, EncryptMatchesEnc) {
  std::string key(64, '1');
  std::string iv(32, '2');

  std::string alias_cmd = ShellEscape(tool_path) + " aes-256-cbc -e -K " + key +
                          " -iv " + iv + " -in " + ShellEscape(in_path) +
                          " -out " + ShellEscape(out_path1);
  std::string enc_cmd = ShellEscape(tool_path) + " enc -aes-256-cbc -e -K " +
                        key + " -iv " + iv + " -in " + ShellEscape(in_path) +
                        " -out " + ShellEscape(out_path2);

  ASSERT_EQ(0, ExecuteCommandExitCode(alias_cmd));
  ASSERT_EQ(0, ExecuteCommandExitCode(enc_cmd));

  std::string alias_out = ReadFileToString(out_path1);
  std::string enc_out = ReadFileToString(out_path2);
  EXPECT_FALSE(alias_out.empty());
  EXPECT_EQ(alias_out, enc_out);
}

TEST_F(CipherAliasTest, DecryptRoundTrip) {
  std::string key(64, '1');
  std::string iv(32, '2');

  std::string enc_cmd = ShellEscape(tool_path) + " enc -aes-256-cbc -e -K " +
                        key + " -iv " + iv + " -in " + ShellEscape(in_path) +
                        " -out " + ShellEscape(out_path1);
  ASSERT_EQ(0, ExecuteCommandExitCode(enc_cmd));

  std::string alias_cmd = ShellEscape(tool_path) + " aes-256-cbc -d -K " + key +
                          " -iv " + iv + " -in " + ShellEscape(out_path1) +
                          " -out " + ShellEscape(out_path2);
  ASSERT_EQ(0, ExecuteCommandExitCode(alias_cmd));

  std::string original = ReadFileToString(in_path);
  std::string decrypted = ReadFileToString(out_path2);
  EXPECT_EQ(original, decrypted);
}

TEST_F(CipherAliasTest, NoCommandFails) {
  std::string cmd = ShellEscape(tool_path);
  EXPECT_NE(0, ExecuteCommandExitCode(cmd));
}

TEST_F(CipherAliasTest, UnknownCommandFails) {
  std::string cmd = ShellEscape(tool_path) + " notacommand";
  EXPECT_NE(0, ExecuteCommandExitCode(cmd));
}

TEST_F(CipherAliasTest, UnsupportedCipherFails) {
  std::string key(64, '1');
  std::string iv(24, '2');
  std::string cmd = ShellEscape(tool_path) + " aes-256-gcm -e -K " + key +
                    " -iv " + iv + " -in " + ShellEscape(in_path) + " -out " +
                    ShellEscape(out_path1);
  EXPECT_NE(0, ExecuteCommandExitCode(cmd));
}

// Known answers for the input written by CipherAliasTest.
static const char kSHA256OfInput[] =
    "844cafd894b46905443ebc6fcc1e478338f4492e2f0ddf064311264cfff3e76b";
static const char kSHA384OfInput[] =
    "4e0c6d68d695a787a379e504981179fc3aaf12afbeada212c3079944ed821cd61"
    "0b2ffdb42e4f030cf24b160b974eaa4";
static const char kSHA512OfInput[] =
    "0c042ee6c5a38e9c0d4937042ce2746b3eda311bb4f605604806e0afd23ed40fca"
    "0e588ec8b4bc3b4862af975d072b87667fc63c6f6d891144793cdf38509814";
#if defined(OPENSSL_WINDOWS)
static const char kTextLineEnding[] = "\r\n";
#else
static const char kTextLineEnding[] = "\n";
#endif

static std::string StdinDigestLine(const char *hex) {
  return std::string("(stdin)= ") + hex + kTextLineEnding;
}

class DigestCommandTest : public CipherAliasTest {
 protected:
  void ExpectStdinOutput(const std::string &args, const std::string &expected) {
    SCOPED_TRACE(args);
    const std::string command = ShellEscape(tool_path) + " " + args + " < " +
                                ShellEscape(in_path) + " > " +
                                ShellEscape(out_path1);
    ASSERT_EQ(0, ExecuteCommandExitCode(command));
    EXPECT_EQ(expected, ReadFileToString(out_path1));
  }
};

TEST_F(DigestCommandTest, StdinKnownAnswers) {
  const struct {
    const char *name;
    const char *hex;
  } kCases[] = {
      {"md5", "897cd73555ce4a6c8f11df90ebf35a24"},
      {"sha1", "2cd9e86158114a3f0a86234d131e61cc82215c3d"},
      {"sha224", "3a09746414dd1069f43892530a402086ac1daab55d8b02ccfbc09601"},
      {"sha256", kSHA256OfInput},
      {"sha384", kSHA384OfInput},
      {"sha512", kSHA512OfInput},
  };
  for (const auto &test : kCases) {
    const std::string expected = StdinDigestLine(test.hex);
    ExpectStdinOutput(test.name, expected);
    ExpectStdinOutput(std::string("dgst -") + test.name, expected);
  }
  ExpectStdinOutput("dgst", StdinDigestLine(kSHA256OfInput));
}

TEST_F(DigestCommandTest, StdinOutputModes) {
  ExpectStdinOutput("sha256 -hex", StdinDigestLine(kSHA256OfInput));
  ExpectStdinOutput("sha256 -r",
                    std::string(kSHA256OfInput) + " *stdin" + kTextLineEnding);
  ExpectStdinOutput("sha256 -hmac key",
                    StdinDigestLine("b6996dc3fe8caf85701f4656055ac924"
                                    "af2726e75a5c260db146f9f1edc3a481"));
}

TEST_F(DigestCommandTest, LastExplicitDigestWins) {
  const auto bytes = HexToBytes(kSHA512OfInput);
  ExpectStdinOutput(
      "sha256 -sha512 -binary",
      std::string(reinterpret_cast<const char *>(bytes.data()), bytes.size()));
  ExpectStdinOutput("sha256 -sha512 -sha384", StdinDigestLine(kSHA384OfInput));
  ExpectStdinOutput("sha256 -sha384 -sha512", StdinDigestLine(kSHA512OfInput));
  ExpectStdinOutput("dgst -sha512 -sha384", StdinDigestLine(kSHA384OfInput));
}

#if !defined(OPENSSL_WINDOWS)
TEST_F(DigestCommandTest, FileNamedStdin) {
  // Resolve the executable before the subprocess changes directory.
  char absolute_tool[PATH_MAX];
  ASSERT_NE(nullptr, realpath(tool_path, absolute_tool));
  char dir[PATH_MAX];
  ASSERT_GT(createTempDirPath(dir), 0u);
  const std::string command =
      "(cd " + ShellEscape(dir) + " && cat > stdin && " +
      ShellEscape(absolute_tool) + " sha256 stdin) < " + ShellEscape(in_path) +
      " > " + ShellEscape(out_path1);
  const int exit_code = ExecuteCommandExitCode(command);
  RemoveFile((std::string(dir) + "/stdin").c_str());
  EXPECT_EQ(0, remove(dir));
  ASSERT_EQ(0, exit_code);
  EXPECT_EQ(std::string("SHA256(stdin)= ") + kSHA256OfInput + "\n",
            ReadFileToString(out_path1));
}
#endif
