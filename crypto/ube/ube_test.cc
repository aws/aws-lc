// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include  <gtest/gtest.h>

#include <openssl/rand.h>

#include <atomic>
#include <vector>

#if defined(OPENSSL_THREADS)
#include <thread>
#endif

#include "internal.h"
#include "../test/ube_test.h"
#include "../test/test_util.h"

class ubeGenerationNumberTest : public::testing::Test {
  private:
    UbeBase ube_base_;

  protected:
    void SetUp() override {
      ube_base_.SetUp();
    }

    void TearDown() override {
      ube_base_.TearDown();
    }

    bool UbeIsSupported() const {
      return ube_base_.UbeIsSupported();
    }

    void allowMockedUbe() const {
      return ube_base_.allowMockedUbe();
    }
};

TEST_F(ubeGenerationNumberTest, BasicTests) {
  uint64_t generation_number = 0;
  if (CRYPTO_get_ube_generation_number(&generation_number) == 0) {
    // In this case, UBE detection is disabled, so just return
    // successfully. This should be a persistent state; check that.
    ASSERT_FALSE(CRYPTO_get_ube_generation_number(&generation_number));
    return;
  }

  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));

  // Check stability.
  uint64_t current_generation_number = generation_number + 1;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&current_generation_number));
  ASSERT_EQ(current_generation_number, generation_number);

  // Check stability again.
  current_generation_number = generation_number + 2;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&current_generation_number));
  ASSERT_EQ(current_generation_number, generation_number);
}

static void MockedDetectionMethodTest(
  std::function<void(uint32_t)> set_method_generation_number) {

  uint64_t generation_number = 0;
  uint64_t cached_generation_number = 0;
  uint32_t mocked_generation_number = 0;

  uint8_t initial_mocked_generation_number[4] = {0};
  ASSERT_TRUE(RAND_bytes(initial_mocked_generation_number, 4));
  mocked_generation_number =
        ((uint32_t)initial_mocked_generation_number[0] << 24) |
        ((uint32_t)initial_mocked_generation_number[1] << 16) |
        ((uint32_t)initial_mocked_generation_number[2] << 8)  |
        ((uint32_t)initial_mocked_generation_number[3]);

  // Testing that UBE generation number is incremented when:
  //   mocked_generation_number + 1
  //   mocked_generation_number + 3
  //   mocked_generation_number - 1
  // Set our starting point and get initial UBE generation number
  set_method_generation_number(mocked_generation_number);
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));

  // Should be stable.
  cached_generation_number = generation_number;
  generation_number = 0;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));
  ASSERT_EQ(generation_number, cached_generation_number);

  // Mock a UBE.
  set_method_generation_number(mocked_generation_number + 1);

  // UBE generation number should have incremented once.
  cached_generation_number = generation_number;
  generation_number = 0;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));
  ASSERT_EQ(generation_number, cached_generation_number + 1);

  // Should be stable again.
  cached_generation_number = generation_number;
  generation_number = 0;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));
  ASSERT_EQ(generation_number, cached_generation_number);

  // Mock another UBE with higher increment.
  set_method_generation_number(mocked_generation_number + 3);

  // Generation number should have incremented once.
  cached_generation_number = generation_number;
  generation_number = 0;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));
  ASSERT_EQ(generation_number, cached_generation_number + 1);

  // Should be stable again.
  cached_generation_number = generation_number;
  generation_number = 0;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));
  ASSERT_EQ(generation_number, cached_generation_number);

  // Mock another UBE but with a strictly smaller value.
  set_method_generation_number(mocked_generation_number - 1);

  // Generation number should have incremented once.
  cached_generation_number = generation_number;
  generation_number = 0;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));
  ASSERT_EQ(generation_number, cached_generation_number + 1);

  // Should be stable again.
  cached_generation_number = generation_number;
  generation_number = 0;
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));
  ASSERT_EQ(generation_number, cached_generation_number);
}

TEST_F(ubeGenerationNumberTest, MockedDetectionMethodTests) {

  allowMockedUbe();

  MockedDetectionMethodTest(
    [](uint32_t gn) {
      set_fork_ube_generation_number_FOR_TESTING(static_cast<uint64_t>(gn));
    }
  );

  MockedDetectionMethodTest(
    [](uint32_t gn) {
      set_vm_ube_generation_number_FOR_TESTING(gn);
    }
  );

  MockedDetectionMethodTest(
    [](uint32_t gn) {
      set_fork_ube_generation_number_FOR_TESTING(static_cast<uint64_t>(gn));
      set_vm_ube_generation_number_FOR_TESTING(gn);
    }
  );

  MockedDetectionMethodTest(
    [](uint32_t gn) {
      set_fork_ube_generation_number_FOR_TESTING(static_cast<uint64_t>(gn));
      set_vm_ube_generation_number_FOR_TESTING(gn + 1);
    }
  );
}

#if defined(OPENSSL_THREADS)
// Readers race the lock-free read path against UBE updates. Each mocked
// UBE must bump the generation exactly once, and every read after the mocks
// are set must return the new generation.
TEST_F(ubeGenerationNumberTest, ConcurrentReadersDuringUpdates) {
  allowMockedUbe();

  constexpr int kReaders = 8;
#if defined(OPENSSL_TSAN) || defined(OPENSSL_ASAN)
  constexpr uint64_t kUpdates = 200;
#else
  constexpr uint64_t kUpdates = 2000;
#endif

  uint64_t start = 0;
  set_fork_ube_generation_number_FOR_TESTING(1);
  set_vm_ube_generation_number_FOR_TESTING(1);
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&start));
  set_fork_ube_generation_number_FOR_TESTING(2);
  ASSERT_TRUE(CRYPTO_get_ube_generation_number(&start));
  ASSERT_GT(start, 0u);

  // The generation every read must return. Only changed while readers are
  // paused. 32 bits, so that 32-bit targets do not need libatomic.
  std::atomic<uint32_t> expected_gn{static_cast<uint32_t>(start)};
  std::atomic<bool> done{false};
  std::atomic<int> failures{0};
  // Readers hold |ube_testing_lock| for reading on every call, and the
  // reader-preferring rwlock would starve the mock setters. Readers step aside
  // while the writer sets the mocks, then race the update it triggers.
  std::atomic<bool> paused{false};
  std::atomic<int> in_flight{0};
  std::vector<std::thread> readers;
  for (int i = 0; i < kReaders; i++) {
    readers.emplace_back([&] {
      while (!done.load()) {
        if (paused.load()) {
          std::this_thread::yield();
          continue;
        }
        in_flight.fetch_add(1);
        if (paused.load()) {
          in_flight.fetch_sub(1);
          continue;
        }
        const uint64_t want = expected_gn.load();
        uint64_t gn = 0;
        const bool ok = CRYPTO_get_ube_generation_number(&gn) && gn == want;
        in_flight.fetch_sub(1);
        if (!ok) {
          failures.fetch_add(1);
          return;
        }
      }
    });
  }

  uint64_t expected = start;
  for (uint64_t i = 1; i <= kUpdates; i++) {
    const uint64_t mocked = 2 + i;
    // An exchange, not a store, so that the load of |in_flight| below cannot
    // pass it. Under qemu armv6 the plain store let readers through.
    paused.exchange(true);
    while (in_flight.load() != 0) {
      std::this_thread::yield();
    }
    // Alternate between a fork-only, a VM-only and a combined UBE.
    if (i % 3 != 1) {
      set_fork_ube_generation_number_FOR_TESTING(mocked);
    }
    if (i % 3 != 0) {
      set_vm_ube_generation_number_FOR_TESTING(static_cast<uint32_t>(mocked));
    }
    expected_gn.store(static_cast<uint32_t>(expected + 1));
    paused.store(false);
    uint64_t gn = 0;
    if (!CRYPTO_get_ube_generation_number(&gn) || gn != expected + 1) {
      failures.fetch_add(1);
      break;
    }
    expected = gn;
  }
  done.store(true);
  for (auto &reader : readers) {
    reader.join();
  }

  EXPECT_EQ(0, failures.load());
  EXPECT_EQ(start + kUpdates, expected);
}
#endif  // OPENSSL_THREADS

TEST_F(ubeGenerationNumberTest, ExpectedSupportTests) {
  uint64_t generation_number = 0;
  // Operating systems where we expect UBE detection to be enabled.
  if (osIsAmazonLinux()) {
    ASSERT_TRUE(CRYPTO_get_ube_generation_number(&generation_number));
  }
}
