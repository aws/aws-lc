// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <gtest/gtest.h>

// Only the frontend binary links OpenSSL; the backend binary shares this main.
#if defined(AWSLC_PROVIDER_MODULE_DIR)
#include "test/test_fixture.h"

#include <openssl/rand.h>

namespace awslc_provider_test {
namespace {

// Raw so an exit() that skips Release cannot free them after OPENSSL_cleanup.
OSSL_LIB_CTX *g_libctx = nullptr;
OSSL_PROVIDER *g_awslc = nullptr;
OSSL_PROVIDER *g_default = nullptr;

class SharedLibCtxEnvironment : public ::testing::Environment {
 public:
  void SetUp() override {
    if (g_default != nullptr) {
      return;
    }
    g_libctx = OSSL_LIB_CTX_new();
    ASSERT_TRUE(g_libctx) << "could not create a library context";

    ASSERT_TRUE(OSSL_PROVIDER_set_default_search_path(
        g_libctx, AWSLC_PROVIDER_MODULE_DIR))
        << "could not point OpenSSL at " << AWSLC_PROVIDER_MODULE_DIR;

    g_awslc = OSSL_PROVIDER_load(g_libctx, kProviderName);
    ASSERT_TRUE(g_awslc) << "could not load the provider from "
                         << AWSLC_PROVIDER_MODULE_DIR
                         << "; OSSL_provider_init may have failed";

    g_default = OSSL_PROVIDER_load(g_libctx, "default");
    ASSERT_TRUE(g_default) << "could not load the default provider";
    
    ASSERT_TRUE(RAND_set1_random_provider(g_libctx, g_awslc))
        << "could not bind the provider as the random provider";
  }

  static void Release() {
    OSSL_PROVIDER_unload(g_default);
    OSSL_PROVIDER_unload(g_awslc);
    OSSL_LIB_CTX_free(g_libctx);
  }
};

}  // namespace

OSSL_LIB_CTX *SharedLibCtx() { return g_libctx; }
OSSL_PROVIDER *SharedAwslc() { return g_awslc; }

}  // namespace awslc_provider_test
#endif

int main(int argc, char **argv) {
  testing::InitGoogleTest(&argc, argv);
#if defined(AWSLC_PROVIDER_MODULE_DIR)
  testing::AddGlobalTestEnvironment(
      new awslc_provider_test::SharedLibCtxEnvironment);
#endif
  const int result = RUN_ALL_TESTS();
#if defined(AWSLC_PROVIDER_MODULE_DIR)
  awslc_provider_test::SharedLibCtxEnvironment::Release();
#endif
  return result;
}
