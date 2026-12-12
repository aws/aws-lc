// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include "test/frontend/operations/mlkem_test.h"

#include <openssl/core_names.h>
#include <openssl/evp.h>

#include <set>
#include <string>
#include <vector>

#include "boundary.h"

namespace awslc_provider_test {
namespace {

class MlKemKemTest : public MlKemTest {
 protected:
  PkeyCtxPtr InitCtx(EVP_PKEY *pkey, bool encapsulate,
                     const char *propq = kRequireAwslc) {
    PkeyCtxPtr ctx(EVP_PKEY_CTX_new_from_pkey(libctx(), pkey, propq));
    if (!ctx ||
        (encapsulate ? EVP_PKEY_encapsulate_init(ctx.get(), nullptr)
                     : EVP_PKEY_decapsulate_init(ctx.get(), nullptr)) <= 0) {
      return nullptr;
    }
    return ctx;
  }
};

TEST_F(MlKemKemTest, InteroperatesWithDefaultInBothDirections) {
  UnapprovedCallCounter unapproved(libctx());

  for (const char *owner : {kRequireAwslc, kRequireDefault}) {
    SCOPED_TRACE(owner);
    PkeyPtr key = Generate(owner);
    ASSERT_TRUE(key);
    const bool ours = std::string(owner) == kRequireAwslc;
    const char *encapsulator = ours ? kRequireDefault : kRequireAwslc;
    const char *decapsulator = ours ? kRequireAwslc : kRequireDefault;

    Bytes ciphertext, sent, received;
    std::string encapsulated_by, decapsulated_by;
    int encapsulate_indicator = -1;
    int decapsulate_indicator = -1;
    ASSERT_TRUE(Encapsulate(key.get(), encapsulator, &ciphertext, &sent,
                            &encapsulated_by,
                            ours ? nullptr : &encapsulate_indicator));
    ASSERT_TRUE(Decapsulate(key.get(), decapsulator, ciphertext, &received,
                            &decapsulated_by,
                            ours ? &decapsulate_indicator : nullptr));
    EXPECT_EQ(sent, received);
    EXPECT_EQ(ours ? "default" : kProviderName, encapsulated_by);
    EXPECT_EQ(ours ? kProviderName : "default", decapsulated_by);
    EXPECT_EQ(ours ? -1 : kFipsBuild, encapsulate_indicator);
    EXPECT_EQ(ours ? kFipsBuild : -1, decapsulate_indicator);
  }
  EXPECT_EQ(0, unapproved.count());
}

TEST_F(MlKemKemTest, AnswersSizeQueriesLikeDefault) {
  PkeyPtr key = Generate(kRequireAwslc);
  ASSERT_TRUE(key);
  Bytes ciphertext, secret;
  ASSERT_TRUE(Encapsulate(key.get(), kRequireDefault, &ciphertext, &secret));

  for (const char *propq : {kRequireAwslc, kRequireDefault}) {
    SCOPED_TRACE(propq);
    PkeyCtxPtr encap = InitCtx(key.get(), true, propq);
    PkeyCtxPtr decap = InitCtx(key.get(), false, propq);
    ASSERT_TRUE(encap);
    ASSERT_TRUE(decap);
    size_t ct_len = 0;
    size_t ss_len = 0;
    EXPECT_EQ(1, EVP_PKEY_encapsulate(encap.get(), nullptr, &ct_len, nullptr,
                                      &ss_len));
    EXPECT_EQ(ciphertext.size(), ct_len);
    EXPECT_EQ(secret.size(), ss_len);
    ct_len = 0;
    EXPECT_EQ(1, EVP_PKEY_encapsulate(encap.get(), nullptr, &ct_len, nullptr,
                                      nullptr));
    EXPECT_EQ(ciphertext.size(), ct_len);
    ss_len = 0;
    EXPECT_EQ(1, EVP_PKEY_decapsulate(decap.get(), nullptr, &ss_len,
                                      ciphertext.data(), ciphertext.size()));
    EXPECT_EQ(secret.size(), ss_len);
  }
}

// The caller's buffer sizes, not the KEM's, bound what AWS-LC writes.
TEST_F(MlKemKemTest, RefusesUndersizedBuffers) {
  PkeyPtr key = Generate(kRequireAwslc);
  ASSERT_TRUE(key);
  Bytes ciphertext, secret;
  ASSERT_TRUE(Encapsulate(key.get(), kRequireDefault, &ciphertext, &secret));

  PkeyCtxPtr encap = InitCtx(key.get(), true);
  ASSERT_TRUE(encap);
  Bytes out(ciphertext.size()), shared(secret.size());
  size_t ct_len = ciphertext.size() - 1;
  size_t ss_len = secret.size();
  ERR_clear_error();
  EXPECT_NE(1, EVP_PKEY_encapsulate(encap.get(), out.data(), &ct_len,
                                    shared.data(), &ss_len));
  EXPECT_FALSE(ProviderErrors(DrainErrors()).empty());

  PkeyCtxPtr decap = InitCtx(key.get(), false);
  ASSERT_TRUE(decap);
  ss_len = secret.size() - 1;
  EXPECT_NE(1, EVP_PKEY_decapsulate(decap.get(), shared.data(), &ss_len,
                                    ciphertext.data(), ciphertext.size()));
  EXPECT_FALSE(ProviderErrors(DrainErrors()).empty());
}

// AWS-LC draws its own encapsulation randomness, so a caller's is refused
// rather than ignored.
TEST_F(MlKemKemTest, DeclaresCtxParamsAndRefusesIkme) {
  PkeyPtr key = Generate(kRequireAwslc);
  ASSERT_TRUE(key);
  PkeyCtxPtr encap = InitCtx(key.get(), true);
  ASSERT_TRUE(encap);
  EXPECT_EQ(std::set<std::string>{},
            Names(EVP_PKEY_CTX_settable_params(encap.get())));
  EXPECT_EQ(std::set<std::string>{OSSL_KEM_PARAM_FIPS_APPROVED_INDICATOR},
            Names(EVP_PKEY_CTX_gettable_params(encap.get())));

  unsigned char ikme[32] = {0};
  OSSL_PARAM params[] = {OSSL_PARAM_construct_octet_string(OSSL_KEM_PARAM_IKME,
                                                           ikme, sizeof(ikme)),
                         OSSL_PARAM_construct_end()};
  ERR_clear_error();
  EXPECT_FALSE(EVP_PKEY_CTX_set_params(encap.get(), params));
  const std::vector<ErrorRecord> ours = ProviderErrors(DrainErrors());
  ASSERT_EQ(1u, ours.size());
  EXPECT_EQ(OSSL_KEM_PARAM_IKME, ours[0].data);
}

}  // namespace
}  // namespace awslc_provider_test
