// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// Compile the public headers as an external consumer, without libcrypto's
// private build define. Remember which library this test is linked against.
#if defined(BORINGSSL_FIPS)
#undef BORINGSSL_FIPS
static constexpr bool kFIPSBuild = true;
#else
static constexpr bool kFIPSBuild = false;
#endif

#include <openssl/service_indicator.h>

#include <openssl/digest.h>

#include <gtest/gtest.h>

TEST(ServiceIndicatorTest, ConsumerWithoutFIPSDefine) {
  uint8_t digest[EVP_MAX_MD_SIZE];
  FIPSStatus approved = AWSLC_NOT_APPROVED;
  int ok = 0;
  CALL_SERVICE_AND_CHECK_APPROVED(
      approved,
      ok = EVP_Digest("test", 4, digest, nullptr, EVP_sha256(), nullptr));
  ASSERT_EQ(1, ok);
  EXPECT_EQ(AWSLC_APPROVED, approved);

  ok = 0;
  CALL_SERVICE_AND_CHECK_APPROVED(
      approved,
      ok = EVP_Digest("test", 4, digest, nullptr, EVP_md5(), nullptr));
  ASSERT_EQ(1, ok);
  EXPECT_EQ(kFIPSBuild ? AWSLC_NOT_APPROVED : AWSLC_APPROVED, approved);
}
