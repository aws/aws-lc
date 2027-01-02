// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// RAND routing through the provider-level random_bytes hook. Bytes come out
// whether or not the hook serves them, so attribution is read from whether
// OpenSSL's own DRBG chain was ever instantiated in the library context.

#include "test/test_fixture.h"

#include <dlfcn.h>

#include <openssl/rand.h>

#include <thread>
#include <vector>

#include "boundary.h"

namespace awslc_provider_test {
namespace {

#ifndef AWSLC_PROVIDER_CONFIG_FILE
#error "AWSLC_PROVIDER_CONFIG_FILE must be defined by the build"
#endif

// RAND_set_DRBG_type refuses once the libctx's primary DRBG exists, and
// RAND_bytes_ex instantiates that DRBG on any call the hook does not serve.
bool OpenSslDrbgInstantiated(OSSL_LIB_CTX *libctx) {
  const bool instantiated =
      !RAND_set_DRBG_type(libctx, nullptr, nullptr, nullptr, nullptr);
  ERR_clear_error();
  return instantiated;
}

// Draws from both entry points the hook serves, and returns whether both
// succeeded with output written and the error queue left clean.
bool DrawBothRandFunctions(OSSL_LIB_CTX *libctx) {
  const Bytes zero(32, 0);
  Bytes pub(zero.size(), 0);
  Bytes priv(zero.size(), 0);
  const bool ok = RAND_bytes_ex(libctx, pub.data(), pub.size(), 0) == 1 &&
                  RAND_priv_bytes_ex(libctx, priv.data(), priv.size(), 0) == 1;
  return ok && pub != zero && priv != zero && ERR_peek_error() == 0;
}

class RandTest : public ::testing::Test {
 protected:
  void SetUp() override {
    ERR_clear_error();
    libctx_.reset(OSSL_LIB_CTX_new());
    ASSERT_TRUE(libctx_);
    ASSERT_TRUE(OSSL_PROVIDER_set_default_search_path(
        libctx_.get(), AWSLC_PROVIDER_MODULE_DIR));
  }

  void TearDown() override { ERR_clear_error(); }

  // Both providers, as deployed, so default's DRBG is there to serve anything
  // the hook does not.
  void LoadProviders() {
    awslc_.reset(OSSL_PROVIDER_load(libctx_.get(), kProviderName));
    ASSERT_TRUE(awslc_);
    default_.reset(OSSL_PROVIDER_load(libctx_.get(), "default"));
    ASSERT_TRUE(default_);
  }

  OSSL_LIB_CTX *libctx() { return libctx_.get(); }

  // Declared first so the providers are released before the libctx.
  LibCtxPtr libctx_;
  ProviderPtr awslc_;
  ProviderPtr default_;
};

TEST_F(RandTest, BoundHookServesBothEntryPoints) {
  ASSERT_NO_FATAL_FAILURE(LoadProviders());
  ASSERT_TRUE(RAND_set1_random_provider(libctx(), awslc_.get()));

  EXPECT_TRUE(DrawBothRandFunctions(libctx()));
  EXPECT_FALSE(OpenSslDrbgInstantiated(libctx()));
}

// AWS-LC keeps a public and a private DRBG state per thread and exports a count
// of the draws from each. Read from the libcrypto the provider already loaded,
// on a new thread, where both counts start at zero.
TEST_F(RandTest, EachEntryPointDrawsFromItsOwnState) {
  ASSERT_NO_FATAL_FAILURE(LoadProviders());
  ASSERT_TRUE(RAND_set1_random_provider(libctx(), awslc_.get()));

  void *crypto = dlopen(AWSLC_CRYPTO_LIBRARY_FILE, RTLD_NOW | RTLD_NOLOAD);
  ASSERT_NE(nullptr, crypto) << dlerror();
  using DrawCount = uint64_t (*)();
  const auto public_draws = reinterpret_cast<DrawCount>(
      dlsym(crypto, "get_public_thread_generate_calls_since_seed"));
  const auto private_draws = reinterpret_cast<DrawCount>(
      dlsym(crypto, "get_private_thread_generate_calls_since_seed"));
  // The provider holds its own reference.
  dlclose(crypto);
  ASSERT_NE(nullptr, public_draws);
  ASSERT_NE(nullptr, private_draws);

  std::thread([&] {
    unsigned char buf[32];
    EXPECT_EQ(1, RAND_bytes_ex(libctx(), buf, sizeof(buf), 0));
    EXPECT_EQ(1u, public_draws());
    EXPECT_EQ(0u, private_draws());

    EXPECT_EQ(1, RAND_priv_bytes_ex(libctx(), buf, sizeof(buf), 0));
    EXPECT_EQ(1u, public_draws());
    EXPECT_EQ(1u, private_draws());
  }).join();
}

TEST_F(RandTest, RefusesStrengthAboveAwslcDrbg) {
  ASSERT_NO_FATAL_FAILURE(LoadProviders());
  ASSERT_TRUE(RAND_set1_random_provider(libctx(), awslc_.get()));

  for (auto *draw : {RAND_bytes_ex, RAND_priv_bytes_ex}) {
    SCOPED_TRACE(draw == RAND_bytes_ex ? "RAND_bytes_ex"
                                       : "RAND_priv_bytes_ex");
    const Bytes zero(32, 0);
    Bytes out = zero;
    EXPECT_NE(1, draw(libctx(), out.data(), out.size(), 257));
    EXPECT_EQ(zero, out);
    const std::vector<ErrorRecord> ours = ProviderErrors(DrainErrors());
    ASSERT_EQ(1u, ours.size());
    EXPECT_EQ((unsigned long)AWSLC_PROV_R_INVALID_PARAMETER, ours[0].reason());
    EXPECT_EQ("strength", ours[0].data);

    EXPECT_EQ(1, draw(libctx(), out.data(), out.size(), 256));
    EXPECT_NE(zero, out);
  }
}

TEST_F(RandTest, UnboundHookIsNotCalled) {
  ASSERT_NO_FATAL_FAILURE(LoadProviders());

  EXPECT_TRUE(DrawBothRandFunctions(libctx()));
  EXPECT_TRUE(OpenSslDrbgInstantiated(libctx()));
}

// The shipped config's [random] section, which names the provider before it is
// loaded.
TEST_F(RandTest, ConfigBindsHook) {
  ASSERT_TRUE(OSSL_LIB_CTX_load_config(libctx(), AWSLC_PROVIDER_CONFIG_FILE));
  ASSERT_TRUE(OSSL_PROVIDER_available(libctx(), kProviderName));

  EXPECT_TRUE(DrawBothRandFunctions(libctx()));
  EXPECT_FALSE(OpenSslDrbgInstantiated(libctx()));
}

// Unloading the bound provider hands RAND back to OpenSSL's DRBG rather than
// leaving the core calling into a torn-down provider context.
TEST_F(RandTest, UnloadWhileBoundFallsBackToDefault) {
  ASSERT_NO_FATAL_FAILURE(LoadProviders());
  ASSERT_TRUE(RAND_set1_random_provider(libctx(), awslc_.get()));
  ASSERT_TRUE(OSSL_PROVIDER_unload(awslc_.release()));
  ASSERT_FALSE(OSSL_PROVIDER_available(libctx(), kProviderName));

  EXPECT_TRUE(DrawBothRandFunctions(libctx()));
  EXPECT_TRUE(OpenSslDrbgInstantiated(libctx()));
}

}  // namespace
}  // namespace awslc_provider_test
