// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_TEST_FRONTEND_OPERATIONS_MLKEM_TEST_H
#define AWSLC_PROVIDER_TEST_FRONTEND_OPERATIONS_MLKEM_TEST_H

// Helpers shared by the ML-KEM key management and KEM suites.

#include "test/test_fixture.h"

#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/params.h>

#include <memory>
#include <string>
#include <vector>

namespace awslc_provider_test {

// ML-KEM-768, the variant libssl's default group uses, unless a test is about
// the variants.
constexpr char kMlKem[] = "ML-KEM-768";

class MlKemTest : public ProviderTest {
 protected:
  PkeyPtr Generate(const char *propq, const Bytes *seed = nullptr,
                   const char *name = kMlKem, int *fips_indicator = nullptr) {
    PkeyCtxPtr ctx(EVP_PKEY_CTX_new_from_name(libctx(), name, propq));
    EVP_PKEY *pkey = nullptr;
    if (!ctx || EVP_PKEY_keygen_init(ctx.get()) <= 0) {
      return nullptr;
    }
    if (seed != nullptr) {
      OSSL_PARAM params[] = {
          OSSL_PARAM_construct_octet_string(
              OSSL_PKEY_PARAM_ML_KEM_SEED,
              const_cast<unsigned char *>(seed->data()), seed->size()),
          OSSL_PARAM_construct_end()};
      if (!EVP_PKEY_CTX_set_params(ctx.get(), params)) {
        return nullptr;
      }
    }
    if (EVP_PKEY_generate(ctx.get(), &pkey) <= 0) {
      return nullptr;
    }
    if (fips_indicator != nullptr) {
      *fips_indicator = FipsIndicator(ctx.get());
    }
    return PkeyPtr(pkey);
  }

  // Encapsulate to |pkey| with the KEM |propq| selects, which |provider|
  // names.
  bool Encapsulate(EVP_PKEY *pkey, const char *propq, Bytes *ciphertext,
                   Bytes *secret, std::string *provider = nullptr,
                   int *fips_indicator = nullptr) {
    PkeyCtxPtr ctx(EVP_PKEY_CTX_new_from_pkey(libctx(), pkey, propq));
    size_t ct_len = 0;
    size_t ss_len = 0;
    if (!ctx || EVP_PKEY_encapsulate_init(ctx.get(), nullptr) <= 0 ||
        EVP_PKEY_encapsulate(ctx.get(), nullptr, &ct_len, nullptr, &ss_len) <=
            0) {
      return false;
    }
    ciphertext->assign(ct_len, 0);
    secret->assign(ss_len, 0);
    if (EVP_PKEY_encapsulate(ctx.get(), ciphertext->data(), &ct_len,
                             secret->data(), &ss_len) <= 0) {
      return false;
    }
    ciphertext->resize(ct_len);
    secret->resize(ss_len);
    if (provider != nullptr) {
      *provider = ProviderOf(ctx.get());
    }
    if (fips_indicator != nullptr) {
      *fips_indicator = FipsIndicator(ctx.get());
    }
    return true;
  }

  bool Decapsulate(EVP_PKEY *pkey, const char *propq, const Bytes &ciphertext,
                   Bytes *secret, std::string *provider = nullptr,
                   int *fips_indicator = nullptr) {
    PkeyCtxPtr ctx(EVP_PKEY_CTX_new_from_pkey(libctx(), pkey, propq));
    size_t ss_len = 0;
    if (!ctx || EVP_PKEY_decapsulate_init(ctx.get(), nullptr) <= 0 ||
        EVP_PKEY_decapsulate(ctx.get(), nullptr, &ss_len, ciphertext.data(),
                             ciphertext.size()) <= 0) {
      return false;
    }
    secret->assign(ss_len, 0);
    if (EVP_PKEY_decapsulate(ctx.get(), secret->data(), &ss_len,
                             ciphertext.data(), ciphertext.size()) <= 0) {
      return false;
    }
    secret->resize(ss_len);
    if (provider != nullptr) {
      *provider = ProviderOf(ctx.get());
    }
    if (fips_indicator != nullptr) {
      *fips_indicator = FipsIndicator(ctx.get());
    }
    return true;
  }

  // Whether a secret encapsulated to |pkey| by |encapsulator| is recovered by
  // |decapsulator|.
  bool AgreesAcross(EVP_PKEY *pkey, const char *encapsulator,
                    const char *decapsulator) {
    Bytes ciphertext, sent, received;
    return Encapsulate(pkey, encapsulator, &ciphertext, &sent) &&
           Decapsulate(pkey, decapsulator, ciphertext, &received) &&
           !sent.empty() && sent == received;
  }
};

}  // namespace awslc_provider_test

#endif  // AWSLC_PROVIDER_TEST_FRONTEND_OPERATIONS_MLKEM_TEST_H
