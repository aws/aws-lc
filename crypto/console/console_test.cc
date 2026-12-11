// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <gtest/gtest.h>
#include <signal.h>

#include <vector>

#include <openssl/base.h>
#include <openssl/err.h>
#include <openssl/pem.h>

#include "internal.h"
#include "../test/test_util.h"

#if !defined(OPENSSL_NO_TTY)

#if defined(OPENSSL_WINDOWS)
#include <windows.h>
#include <io.h>
#define dup _dup
#define dup2 _dup2
#define fileno _fileno
#define close _close
#else
#include <unistd.h>
#endif


#if !defined(OPENSSL_ANDROID)
// On Android, when running from an APK, |tmpfile| does not work. See
// b/36991167#comment8.

// Consolidated password testing
class PemPasswdTest : public testing::Test {
 protected:
  void SetUp() override {
#if defined(OPENSSL_WINDOWS)
    _putenv_s("AWSLC_CONSOLE_NO_TTY_DETECT", "1");
#else
    setenv("AWSLC_CONSOLE_NO_TTY_DETECT", "1", 1);
#endif

    // Save original file descriptors
    original_stdin = dup(fileno(stdin));
    original_stderr = dup(fileno(stderr));

    // Create temporary files
    stdin_file = createRawTempFILE();
    stderr_file = createRawTempFILE();
    ASSERT_TRUE(stdin_file != nullptr);
    ASSERT_TRUE(stderr_file != nullptr);

    // Redirect stdin/stderr to our temp files
    ASSERT_NE(-1, dup2(fileno(stdin_file), fileno(stdin)));
    ASSERT_NE(-1, dup2(fileno(stderr_file), fileno(stderr)));

    // Initialize console for each test
    openssl_console_acquire_mutex();
    ASSERT_TRUE(openssl_console_open());
  }

  void TearDown() override {
#if defined(OPENSSL_WINDOWS)
    _putenv_s("AWSLC_CONSOLE_NO_TTY_DETECT", ""); 
#else
    unsetenv("AWSLC_CONSOLE_NO_TTY_DETECT");
#endif

    // Close console for each test
    ASSERT_TRUE(openssl_console_close());
    openssl_console_release_mutex();

    // Restore original streams
    ASSERT_NE(-1, dup2(original_stdin, fileno(stdin)));
    ASSERT_NE(-1, dup2(original_stderr, fileno(stderr)));

    // Close temp files
    if (stdin_file) {
      fclose(stdin_file);
    }
    if (stderr_file) {
      fclose(stderr_file);
    }
  }

  void MockStdinInput(const std::string& input) {
    ASSERT_GT(fwrite(input.c_str(), 1, input.length(), stdin_file), (size_t)0);
    rewind(stdin_file);
  }

  std::string GetStderrOutput() {
    std::string output;
    char buf[1024];
    rewind(stderr_file);
    while (fgets(buf, sizeof(buf), stderr_file) != nullptr) {
      output += buf;
    }

    return output;
  }

  void ResetTempFiles() {
    fclose(stdin_file);
    fclose(stderr_file);

    stdin_file = tmpfile();
    stderr_file = tmpfile();
    ASSERT_TRUE(stdin_file != nullptr);
    ASSERT_TRUE(stderr_file != nullptr);

    // Redirect stdin/stderr to our NEW temp files
    ASSERT_NE(-1, dup2(fileno(stdin_file), fileno(stdin)));
    ASSERT_NE(-1, dup2(fileno(stderr_file), fileno(stderr)));
  }


  FILE* stdin_file = nullptr;
  FILE* stderr_file = nullptr;
  int original_stdin = -1;
  int original_stderr = -1;
  const char* default_prompt = "Enter password:";
};

TEST_F(PemPasswdTest, DefaultCallbackReportsReadError) {
  ASSERT_TRUE(openssl_console_close());
  openssl_console_release_mutex();

  char buf[32];
  memset(buf, 0x5a, sizeof(buf));
  clearerr(stdin);
  const int ret = PEM_def_callback(buf, sizeof(buf), 1, nullptr);
  clearerr(stdin);

  openssl_console_acquire_mutex();
  ASSERT_TRUE(openssl_console_open());

  EXPECT_EQ(-1, ret);
  for (const char value : buf) {
    EXPECT_EQ(0, value);
  }
  ERR_clear_error();
}

// Test basic password functionality with various inputs
TEST_F(PemPasswdTest, PasswordInputVariations) {
  struct TestCase {
    std::string description;
    std::string input;
    int min_size;
    int expected_result;
    std::string expected_output;
  };

  std::vector<TestCase> test_cases = {
    // Normal password
    {"Normal password", "test_password\n", 0, 0, "test_password"},
    //
    // // Empty password
    {"Empty password allowed", "\n", 0, 0, ""},
    {"Empty password rejected", "\n", 2, -1, ""},

    // Length requirements
    {"Password too short", "short\n", 10, -1, "short"},
    {"Password meets min length", "longenoughpass\n", 10, 0, "longenoughpass"},

    // Special characters
    {"Special characters", "!@#$%^&*()\n", 0, 0, "!@#$%^&*()"},
    {"Unicode characters", "パスワード\n", 0, 0, "パスワード"}
  };

  for (const auto& tc : test_cases) {
    SCOPED_TRACE(tc.description);

    char buf[1024] = {0};
    MockStdinInput(tc.input);

    ASSERT_TRUE(openssl_console_write(default_prompt));

    ASSERT_EQ(openssl_console_read(buf, tc.min_size, sizeof(buf), 0), tc.expected_result);

    if (tc.expected_result == 0) {
      ASSERT_STREQ(buf, tc.expected_output.c_str());
    }

    // Verify prompt was written
    std::string output = GetStderrOutput();
    ASSERT_TRUE(output.find(default_prompt) != std::string::npos);

    ResetTempFiles();
  }
}

TEST_F(PemPasswdTest, RedirectedCRLFInput) {
  // createRawTempFILE opens in binary mode, like the Windows CLI's stdin.
  MockStdinInput("password\r\n\r\nwith\rcarriage\r\n");
#if defined(OPENSSL_WINDOWS)
  const char *expected[] = {"password", "", "with\rcarriage"};
#else
  // A CR is part of the password on POSIX, not a line terminator.
  const char *expected[] = {"password\r", "\r", "with\rcarriage\r"};
#endif
  for (const char *password : expected) {
    char buf[1024];
    ASSERT_EQ(0, openssl_console_read(buf, 0, sizeof(buf), 0));
    EXPECT_STREQ(password, buf);
  }
}

// Test password verification flow (matching and non-matching)
TEST_F(PemPasswdTest, PasswordVerification) {
  struct TestCase {
    std::string description;
    std::string first_password;
    std::string second_password;
    bool should_match;
  };

  std::vector<TestCase> test_cases = {
    {"Matching passwords", "test_password\n", "test_password\n", true},
    {"Non-matching passwords", "password1\n", "password2\n", false}
  };

  for (const auto& tc : test_cases) {
    SCOPED_TRACE(tc.description);

    char buf1[1024] = {0};
    char buf2[1024] = {0};

    // Mock both password inputs
    std::string combined_input = tc.first_password + tc.second_password;
    MockStdinInput(combined_input);

    // First password entry
    ASSERT_TRUE(openssl_console_write(default_prompt));
    ASSERT_EQ(0, openssl_console_read(buf1, 0, sizeof(buf1), 0));

    // Verification prompt
    ASSERT_TRUE(openssl_console_write("Verifying - "));
    ASSERT_TRUE(openssl_console_write(default_prompt));
    ASSERT_EQ(0, openssl_console_read(buf2, 0, sizeof(buf2), 0));

    // Verify match/mismatch as expected
    if (tc.should_match) {
      ASSERT_STREQ(buf1, buf2);
    } else {
      ASSERT_STRNE(buf1, buf2);
    }

    // Verify prompts were written
    std::string output = GetStderrOutput();
    ASSERT_TRUE(output.find(default_prompt) != std::string::npos);
    ASSERT_TRUE(output.find("Verifying - ") != std::string::npos);

    ResetTempFiles();
  }
}

// Test buffer handling (truncation of long passwords)
TEST_F(PemPasswdTest, BufferHandling) {
  // Small buffer to test truncation
  char small_buf[16] = {0};

  // Create a password longer than the buffer
  std::string long_password(32, 'a');
  long_password += "\n";

  MockStdinInput(long_password);
  ASSERT_TRUE(openssl_console_write(default_prompt));
  ASSERT_EQ(0, openssl_console_read(small_buf, 0, sizeof(small_buf),0));

  // Verify the password was truncated to fit the buffer (15 chars + null terminator)
  std::string expected(15, 'a');
  ASSERT_STREQ(small_buf, expected.c_str());
}

// Test echo modes
TEST_F(PemPasswdTest, EchoModes) {
  const char* test_password = "test_password\n";
  char buf_no_echo[1024] = {0};
  char buf_with_echo[1024] = {0};

  // Test with echo disabled
  MockStdinInput(test_password);
  ASSERT_TRUE(openssl_console_write(default_prompt));
  ASSERT_EQ(0, openssl_console_read(buf_no_echo, 0, sizeof(buf_no_echo), 0));

  // Test with echo enabled
  MockStdinInput(test_password);
  ASSERT_TRUE(openssl_console_write(default_prompt));
  ASSERT_EQ(0, openssl_console_read(buf_with_echo, 0, sizeof(buf_with_echo), 1));

  // Both should have the same result
  ASSERT_STREQ(buf_no_echo, "test_password");
  ASSERT_STREQ(buf_with_echo, "test_password");
}
#endif

#if defined(OPENSSL_WINDOWS) && GTEST_HAS_DEATH_TEST
// The interactive Windows path (|ReadConsoleW| + |WideCharToMultiByte|) needs a
// real console. Each case runs in a death-test child so it can swap the
// process console without affecting the test runner.

static bool WriteConsoleLine(HANDLE in, const wchar_t *line) {
  std::vector<INPUT_RECORD> records;
  for (const wchar_t *c = line;; c++) {
    INPUT_RECORD rec = {};
    rec.EventType = KEY_EVENT;
    rec.Event.KeyEvent.bKeyDown = TRUE;
    rec.Event.KeyEvent.wRepeatCount = 1;
    if (*c == L'\0') {
      rec.Event.KeyEvent.wVirtualKeyCode = VK_RETURN;
      rec.Event.KeyEvent.uChar.UnicodeChar = L'\r';
    } else {
      rec.Event.KeyEvent.uChar.UnicodeChar = *c;
    }
    records.push_back(rec);
    if (*c == L'\0') {
      break;
    }
  }
  DWORD written = 0;
  return FlushConsoleInputBuffer(in) &&
         WriteConsoleInputW(in, records.data(), (DWORD)records.size(),
                            &written) &&
         written == records.size();
}

// Wine's console emulation does not support driving input this way, and Intel
// SDE's Pin crashes in the death-test child; neither is the code path these
// tests exist to cover.
static bool RunningUnderWine() {
  HMODULE ntdll = GetModuleHandleW(L"ntdll.dll");
  return ntdll != NULL && GetProcAddress(ntdll, "wine_get_version") != NULL;
}

// Types |line| into a fresh console and reads it back with a |kMaxSize|-byte
// buffer followed by a canary. Exits 0 if the result and canary are as
// expected, nonzero otherwise.
static void ReadFromConsoleAndExit(const wchar_t *line, int expected_ret,
                                   const char *expected_buf) {
  static const int kMaxSize = 8;
  static const char kCanary = 0x5a;

  FreeConsole();
  if (!AllocConsole()) {
    fprintf(stderr, "AllocConsole failed: %lu\n", GetLastError());
    exit(3);
  }
  HANDLE in = CreateFileW(L"CONIN$", GENERIC_READ | GENERIC_WRITE,
                          FILE_SHARE_READ | FILE_SHARE_WRITE, NULL,
                          OPEN_EXISTING, 0, NULL);
  if (in == INVALID_HANDLE_VALUE || !SetStdHandle(STD_INPUT_HANDLE, in) ||
      !WriteConsoleLine(in, line)) {
    fprintf(stderr, "console setup failed: %lu\n", GetLastError());
    exit(3);
  }

  char buf[kMaxSize + 1];
  memset(buf, 0, sizeof(buf));
  buf[kMaxSize] = kCanary;

  openssl_console_acquire_mutex();
  if (!openssl_console_open()) {
    exit(4);
  }
  int ret = openssl_console_read(buf, 0, kMaxSize, 0);
  openssl_console_close();
  openssl_console_release_mutex();

  if (buf[kMaxSize] != kCanary) {
    fprintf(stderr, "canary overwritten\n");
    exit(5);
  }
  if (ret != expected_ret) {
    fprintf(stderr, "ret = %d, want %d\n", ret, expected_ret);
    exit(6);
  }
  if (expected_buf != NULL && strcmp(buf, expected_buf) != 0) {
    fprintf(stderr, "buf mismatch\n");
    exit(7);
  }
  exit(0);
}

static void EchoDisableFailureAndExit() {
  FreeConsole();
  if (!AllocConsole()) {
    exit(3);
  }
  HANDLE in = CreateFileW(L"CONIN$", GENERIC_READ | GENERIC_WRITE,
                          FILE_SHARE_READ | FILE_SHARE_WRITE, NULL,
                          OPEN_EXISTING, 0, NULL);
  if (in == INVALID_HANDLE_VALUE || !SetStdHandle(STD_INPUT_HANDLE, in)) {
    exit(3);
  }

  openssl_console_acquire_mutex();
  if (!openssl_console_open() ||
      !SetStdHandle(STD_INPUT_HANDLE, INVALID_HANDLE_VALUE)) {
    exit(4);
  }

  ERR_clear_error();
  char buf[8] = {0};
  const int ret = openssl_console_read(buf, 0, sizeof(buf), 0);
  const uint32_t error = ERR_get_error();

  SetStdHandle(STD_INPUT_HANDLE, in);
  openssl_console_close();
  openssl_console_release_mutex();

  if (ret != -1) {
    exit(5);
  }
  if (ERR_GET_LIB(error) != ERR_LIB_SYS) {
    exit(6);
  }
  exit(0);
}

TEST(ConsoleWindowsTest, EchoDisableFailureStopsRead) {
  if (RunningUnderWine() || runtimeEmulationIsIntelSde()) {
    GTEST_SKIP() << "Not supported under Wine or Intel SDE";
  }
  EXPECT_EXIT(EchoDisableFailureAndExit(), ::testing::ExitedWithCode(0), "");
}

// U+00E9 is one UTF-16 unit and two UTF-8 bytes. With |kMaxSize| = 8, the
// trailing newline the console appends is stripped, but it and the NUL still
// count against the buffer during conversion.
TEST(ConsoleWindowsTest, ReadConsoleUtf8FitsExactly) {
  if (RunningUnderWine() || runtimeEmulationIsIntelSde()) {
    GTEST_SKIP() << "Not supported under Wine or Intel SDE";
  }
  // 6 bytes + '\n' + NUL = 8 bytes.
  EXPECT_EXIT(ReadFromConsoleAndExit(L"\u00e9\u00e9\u00e9", 0,
                                     "\xc3\xa9\xc3\xa9\xc3\xa9"),
              ::testing::ExitedWithCode(0), "");
}

TEST(ConsoleWindowsTest, ReadConsoleUtf8OneByteTooLong) {
  if (RunningUnderWine() || runtimeEmulationIsIntelSde()) {
    GTEST_SKIP() << "Not supported under Wine or Intel SDE";
  }
  // 7 bytes + '\n' + NUL = 9 bytes: must be rejected without writing past
  // the buffer.
  EXPECT_EXIT(ReadFromConsoleAndExit(L"\u00e9\u00e9\u00e9a", -1, NULL),
              ::testing::ExitedWithCode(0), "");
}
#endif  // OPENSSL_WINDOWS && GTEST_HAS_DEATH_TEST

#endif  // !OPENSSL_NO_TTY
