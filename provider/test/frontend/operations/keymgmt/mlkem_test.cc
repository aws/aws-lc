// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include "test/frontend/operations/mlkem_test.h"

#include <openssl/core_names.h>
#include <openssl/decoder.h>
#include <openssl/encoder.h>
#include <openssl/evp.h>

#include <algorithm>
#include <set>
#include <string>
#include <vector>

#include "boundary.h"

namespace awslc_provider_test {
namespace {

Bytes Seed(unsigned char fill) { return Bytes(64, fill); }

class MlKemKeymgmtTest : public MlKemTest {
 protected:
  // DER PrivateKeyInfo for |pkey| from default's encoder, in its default form.
  Bytes EncodeWithDefault(EVP_PKEY *pkey) {
    OSSL_ENCODER_CTX *ctx = OSSL_ENCODER_CTX_new_for_pkey(
        pkey, EVP_PKEY_KEYPAIR, "DER", "PrivateKeyInfo", kRequireDefault);
    unsigned char *der = nullptr;
    size_t der_len = 0;
    Bytes out;
    if (ctx != nullptr && OSSL_ENCODER_CTX_get_num_encoders(ctx) > 0 &&
        OSSL_ENCODER_to_data(ctx, &der, &der_len)) {
      out.assign(der, der + der_len);
    }
    OPENSSL_free(der);
    OSSL_ENCODER_CTX_free(ctx);
    return out;
  }

  PkeyPtr DecodeWithDefault(const Bytes &der) {
    EVP_PKEY *pkey = nullptr;
    OSSL_DECODER_CTX *ctx = OSSL_DECODER_CTX_new_for_pkey(
        &pkey, "DER", "PrivateKeyInfo", kMlKem, EVP_PKEY_KEYPAIR, libctx(),
        kRequireDefault);
    const unsigned char *data = der.data();
    size_t len = der.size();
    if (ctx == nullptr || !OSSL_DECODER_from_data(ctx, &data, &len)) {
      EVP_PKEY_free(pkey);
      pkey = nullptr;
    }
    OSSL_DECODER_CTX_free(ctx);
    return PkeyPtr(pkey);
  }

  static std::set<std::string> ExportedNames(const EVP_PKEY *pkey,
                                             int selection) {
    OSSL_PARAM *params = nullptr;
    if (!EVP_PKEY_todata(pkey, selection, &params)) {
      return {"<export failed>"};
    }
    std::set<std::string> names = Names(params);
    OSSL_PARAM_free(params);
    return names;
  }
};

// awslc -> default: our export carries the seed, so default's encoder writes
// it and its decoder reads the same seed back.
TEST_F(MlKemKeymgmtTest, DefaultEncodesAwslcKeyWithItsSeed) {
  PkeyPtr key = Generate(kRequireAwslc);
  ASSERT_TRUE(key);
  EXPECT_EQ(kProviderName, ProviderOf(key.get()));
  EXPECT_EQ(0ul, ERR_peek_error())
      << "a successful keygen left the queue dirty";
  const Bytes seed = Octets(key.get(), OSSL_PKEY_PARAM_ML_KEM_SEED);
  ASSERT_EQ(64u, seed.size());

  const Bytes der = EncodeWithDefault(key.get());
  ASSERT_FALSE(der.empty());
  PkeyPtr decoded = DecodeWithDefault(der);
  ASSERT_TRUE(decoded);
  EXPECT_EQ("default", ProviderOf(decoded.get()));
  EXPECT_EQ(seed, Octets(decoded.get(), OSSL_PKEY_PARAM_ML_KEM_SEED));
  EXPECT_EQ(Octets(key.get(), OSSL_PKEY_PARAM_PRIV_KEY),
            Octets(decoded.get(), OSSL_PKEY_PARAM_PRIV_KEY));
  EXPECT_EQ(1, EVP_PKEY_eq(key.get(), decoded.get()));
}

// default -> awslc, for each parameter set and private-key shape the import
// branches on.
TEST_F(MlKemKeymgmtTest, ImportsEachPrivateKeyShape) {
  for (const char *name : {"ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"}) {
    SCOPED_TRACE(name);
    PkeyPtr original = Generate(kRequireDefault, nullptr, name);
    ASSERT_TRUE(original);
    const Bytes seed = Octets(original.get(), OSSL_PKEY_PARAM_ML_KEM_SEED);
    const Bytes priv = Octets(original.get(), OSSL_PKEY_PARAM_PRIV_KEY);
    ASSERT_FALSE(seed.empty());
    ASSERT_FALSE(priv.empty());

    const struct {
      const char *name;
      std::vector<std::pair<const char *, Bytes>> octets;
      bool has_seed;
    } kShapes[] = {
        {"seed", {{OSSL_PKEY_PARAM_ML_KEM_SEED, seed}}, true},
        {"priv", {{OSSL_PKEY_PARAM_PRIV_KEY, priv}}, false},
        {"seed+priv",
         {{OSSL_PKEY_PARAM_ML_KEM_SEED, seed},
          {OSSL_PKEY_PARAM_PRIV_KEY, priv}},
         true},
    };
    for (const auto &shape : kShapes) {
      SCOPED_TRACE(shape.name);
      ParamsPtr params = OctetParams(shape.octets);
      ASSERT_TRUE(params);
      PkeyPtr imported =
          FromData(name, kRequireAwslc, EVP_PKEY_KEYPAIR, params.get());
      ASSERT_TRUE(imported);
      EXPECT_EQ(kProviderName, ProviderOf(imported.get()));
      Bytes got;
      EXPECT_EQ(shape.has_seed,
                GetOctets(imported.get(), OSSL_PKEY_PARAM_ML_KEM_SEED, &got));
      EXPECT_EQ(1, EVP_PKEY_eq(original.get(), imported.get()));
      EXPECT_TRUE(AgreesAcross(imported.get(), kRequireDefault, kRequireAwslc));
    }
    // The default key itself, imported implicitly by the awslc KEM.
    EXPECT_TRUE(AgreesAcross(original.get(), kRequireDefault, kRequireAwslc));
  }
}

// OpenSSL's hybrid key managers import an ML-KEM public key under a key pair
// selection.
TEST_F(MlKemKeymgmtTest, ImportsPublicKeyUnderKeypairSelection) {
  PkeyPtr peer = Generate(kRequireDefault);
  ASSERT_TRUE(peer);
  ParamsPtr params = OctetParams(
      {{OSSL_PKEY_PARAM_PUB_KEY, Octets(peer.get(), OSSL_PKEY_PARAM_PUB_KEY)}});
  ASSERT_TRUE(params);

  PkeyPtr pub = FromData(kMlKem, kRequireAwslc, EVP_PKEY_KEYPAIR, params.get());
  ASSERT_TRUE(pub);
  EXPECT_EQ(kProviderName, ProviderOf(pub.get()));
  EXPECT_EQ(std::set<std::string>{OSSL_PKEY_PARAM_PUB_KEY},
            ExportedNames(pub.get(), EVP_PKEY_KEYPAIR));
  Bytes ciphertext, sent, received;
  ASSERT_TRUE(Encapsulate(pub.get(), kRequireAwslc, &ciphertext, &sent));
  ASSERT_TRUE(Decapsulate(peer.get(), kRequireDefault, ciphertext, &received));
  EXPECT_EQ(sent, received);
}

// AWS-LC derives the public key from the private key and takes no caller's
// public key to compare, so the provider compares one supplied beside it.
TEST_F(MlKemKeymgmtTest, RefusesPublicKeyNotMatchingPrivateKey) {
  PkeyPtr key = Generate(kRequireDefault);
  PkeyPtr other = Generate(kRequireDefault);
  ASSERT_TRUE(key);
  ASSERT_TRUE(other);
  ParamsPtr params = OctetParams(
      {{OSSL_PKEY_PARAM_PRIV_KEY, Octets(key.get(), OSSL_PKEY_PARAM_PRIV_KEY)},
       {OSSL_PKEY_PARAM_PUB_KEY,
        Octets(other.get(), OSSL_PKEY_PARAM_PUB_KEY)}});
  ASSERT_TRUE(params);

  ERR_clear_error();
  EXPECT_FALSE(FromData(kMlKem, kRequireAwslc, EVP_PKEY_KEYPAIR, params.get()));
  const std::vector<ErrorRecord> ours = ProviderErrors(DrainErrors());
  ASSERT_EQ(1u, ours.size());
  EXPECT_EQ((unsigned long)AWSLC_PROV_R_INVALID_PARAMETER, ours[0].reason());
  EXPECT_EQ(OSSL_PKEY_PARAM_PUB_KEY, ours[0].data);
}

// A seed and expanded key that disagree reach AWS-LC as one PKCS#8 key, and
// AWS-LC's rejection is reported under the provider's library.
TEST_F(MlKemKeymgmtTest, ReportsAwslcRejectionOfInconsistentPrivateKey) {
  PkeyPtr key = Generate(kRequireDefault);
  PkeyPtr other = Generate(kRequireDefault);
  ASSERT_TRUE(key);
  ASSERT_TRUE(other);
  ParamsPtr params =
      OctetParams({{OSSL_PKEY_PARAM_ML_KEM_SEED,
                    Octets(key.get(), OSSL_PKEY_PARAM_ML_KEM_SEED)},
                   {OSSL_PKEY_PARAM_PRIV_KEY,
                    Octets(other.get(), OSSL_PKEY_PARAM_PRIV_KEY)}});
  ASSERT_TRUE(params);

  ERR_clear_error();
  EXPECT_FALSE(FromData(kMlKem, kRequireAwslc, EVP_PKEY_KEYPAIR, params.get()));
  EXPECT_FALSE(ProviderErrors(DrainErrors()).empty());
}

// libssl's TLS server path: an empty key from paramgen, then the client's
// public key.
TEST_F(MlKemKeymgmtTest, EmptyKeyTakesEncodedPublicKeyOnce) {
  PkeyPtr client = Generate(kRequireDefault);
  ASSERT_TRUE(client);
  const Bytes client_pub = Octets(client.get(), OSSL_PKEY_PARAM_PUB_KEY);

  PkeyCtxPtr ctx(EVP_PKEY_CTX_new_from_name(libctx(), kMlKem, kRequireAwslc));
  EVP_PKEY *raw = nullptr;
  ASSERT_TRUE(ctx);
  ASSERT_GT(EVP_PKEY_paramgen_init(ctx.get()), 0);
  ASSERT_GT(EVP_PKEY_paramgen(ctx.get(), &raw), 0);
  PkeyPtr server(raw);
  EXPECT_EQ(kProviderName, ProviderOf(server.get()));
  Bytes pub;
  EXPECT_FALSE(GetOctets(server.get(), OSSL_PKEY_PARAM_PUB_KEY, &pub));

  ERR_clear_error();
  EXPECT_FALSE(
      EVP_PKEY_set1_encoded_public_key(server.get(), client_pub.data(), 0));
  EXPECT_FALSE(ProviderErrors(DrainErrors()).empty());

  ASSERT_TRUE(EVP_PKEY_set1_encoded_public_key(server.get(), client_pub.data(),
                                               client_pub.size()));
  Bytes ciphertext, sent, received;
  ASSERT_TRUE(Encapsulate(server.get(), kRequireAwslc, &ciphertext, &sent));
  ASSERT_TRUE(
      Decapsulate(client.get(), kRequireDefault, ciphertext, &received));
  EXPECT_EQ(sent, received);

  ERR_clear_error();
  EXPECT_FALSE(EVP_PKEY_set1_encoded_public_key(server.get(), client_pub.data(),
                                                client_pub.size()));
  const std::vector<ErrorRecord> ours = ProviderErrors(DrainErrors());
  ASSERT_EQ(1u, ours.size());
  EXPECT_EQ(OSSL_PKEY_PARAM_ENCODED_PUBLIC_KEY, ours[0].data);
}

TEST_F(MlKemKeymgmtTest, ReportsParamsLikeDefault) {
  for (const char *name : {"ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"}) {
    SCOPED_TRACE(name);
    PkeyPtr ours = Generate(kRequireAwslc, nullptr, name);
    PkeyPtr theirs = Generate(kRequireDefault, nullptr, name);
    ASSERT_TRUE(ours);
    ASSERT_TRUE(theirs);
    EXPECT_EQ(EVP_PKEY_get_bits(theirs.get()), EVP_PKEY_get_bits(ours.get()));
    EXPECT_EQ(EVP_PKEY_get_security_bits(theirs.get()),
              EVP_PKEY_get_security_bits(ours.get()));
    EXPECT_EQ(EVP_PKEY_get_size(theirs.get()), EVP_PKEY_get_size(ours.get()));
    for (const char *param :
         {OSSL_PKEY_PARAM_ML_KEM_SEED, OSSL_PKEY_PARAM_PRIV_KEY,
          OSSL_PKEY_PARAM_PUB_KEY, OSSL_PKEY_PARAM_ENCODED_PUBLIC_KEY}) {
      size_t ours_len = 0;
      size_t theirs_len = 0;
      EXPECT_TRUE(EVP_PKEY_get_octet_string_param(ours.get(), param, nullptr, 0,
                                                  &ours_len));
      EXPECT_TRUE(EVP_PKEY_get_octet_string_param(theirs.get(), param, nullptr,
                                                  0, &theirs_len));
      EXPECT_EQ(theirs_len, ours_len) << param;
    }
  }
}

TEST_F(MlKemKeymgmtTest, DeclaresParamsLikeDefault) {
  PkeyPtr ours = Generate(kRequireAwslc);
  PkeyPtr theirs = Generate(kRequireDefault);
  ASSERT_TRUE(ours);
  ASSERT_TRUE(theirs);
  EXPECT_EQ(Names(EVP_PKEY_gettable_params(theirs.get())),
            Names(EVP_PKEY_gettable_params(ours.get())));
  EXPECT_EQ(Names(EVP_PKEY_settable_params(theirs.get())),
            Names(EVP_PKEY_settable_params(ours.get())));

  for (const char *propq : {kRequireAwslc, kRequireDefault}) {
    SCOPED_TRACE(propq);
    PkeyCtxPtr fromdata(EVP_PKEY_CTX_new_from_name(libctx(), kMlKem, propq));
    ASSERT_TRUE(fromdata);
    ASSERT_GT(EVP_PKEY_fromdata_init(fromdata.get()), 0);
    EXPECT_EQ(
        (std::set<std::string>{OSSL_PKEY_PARAM_ML_KEM_SEED,
                               OSSL_PKEY_PARAM_PRIV_KEY,
                               OSSL_PKEY_PARAM_PUB_KEY}),
        Names(EVP_PKEY_fromdata_settable(fromdata.get(), EVP_PKEY_KEYPAIR)));
  }

  PkeyCtxPtr gen(EVP_PKEY_CTX_new_from_name(libctx(), kMlKem, kRequireAwslc));
  ASSERT_TRUE(gen);
  ASSERT_GT(EVP_PKEY_keygen_init(gen.get()), 0);
  EXPECT_EQ(std::set<std::string>{OSSL_PKEY_PARAM_ML_KEM_SEED},
            Names(EVP_PKEY_CTX_settable_params(gen.get())));
  EXPECT_EQ(std::set<std::string>{OSSL_PKEY_PARAM_FIPS_APPROVED_INDICATOR},
            Names(EVP_PKEY_CTX_gettable_params(gen.get())));
}

TEST_F(MlKemKeymgmtTest, ExportsBySelection) {
  PkeyPtr key = Generate(kRequireAwslc);
  ASSERT_TRUE(key);
  EXPECT_EQ(std::set<std::string>{OSSL_PKEY_PARAM_PUB_KEY},
            ExportedNames(key.get(), EVP_PKEY_PUBLIC_KEY));
  EXPECT_EQ((std::set<std::string>{OSSL_PKEY_PARAM_ML_KEM_SEED,
                                   OSSL_PKEY_PARAM_PRIV_KEY,
                                   OSSL_PKEY_PARAM_PUB_KEY}),
            ExportedNames(key.get(), EVP_PKEY_KEYPAIR));
}

TEST_F(MlKemKeymgmtTest, DuplicatesMatchesAndValidates) {
  PkeyPtr key = Generate(kRequireAwslc);
  PkeyPtr other = Generate(kRequireAwslc);
  ASSERT_TRUE(key);
  ASSERT_TRUE(other);

  PkeyPtr dup(EVP_PKEY_dup(key.get()));
  ASSERT_TRUE(dup);
  EXPECT_EQ(kProviderName, ProviderOf(dup.get()));
  EXPECT_EQ(Octets(key.get(), OSSL_PKEY_PARAM_ML_KEM_SEED),
            Octets(dup.get(), OSSL_PKEY_PARAM_ML_KEM_SEED));
  EXPECT_EQ(1, EVP_PKEY_eq(key.get(), dup.get()));
  EXPECT_EQ(0, EVP_PKEY_eq(key.get(), other.get()));

  PkeyCtxPtr check(
      EVP_PKEY_CTX_new_from_pkey(libctx(), dup.get(), kRequireAwslc));
  ASSERT_TRUE(check);
  EXPECT_EQ(1, EVP_PKEY_check(check.get()));
  EXPECT_EQ(1, EVP_PKEY_public_check(check.get()));

  // A key with no private half takes its own duplication path.
  PkeyPtr pub = CopyInto(key.get(), kMlKem, kRequireAwslc, EVP_PKEY_PUBLIC_KEY);
  ASSERT_TRUE(pub);
  PkeyPtr pub_dup(EVP_PKEY_dup(pub.get()));
  ASSERT_TRUE(pub_dup);
  EXPECT_EQ(kProviderName, ProviderOf(pub_dup.get()));
  EXPECT_EQ(1, EVP_PKEY_eq(pub.get(), pub_dup.get()));
  EXPECT_EQ(std::set<std::string>{OSSL_PKEY_PARAM_PUB_KEY},
            ExportedNames(pub_dup.get(), EVP_PKEY_KEYPAIR));
}

// AWS-LC rejects an out-of-range public key at import and at set, under the
// provider's library.
TEST_F(MlKemKeymgmtTest, RejectsOutOfRangePublicKey) {
  PkeyPtr peer = Generate(kRequireDefault);
  ASSERT_TRUE(peer);
  // Every coefficient 0xfff, which is not below the modulus q = 3329.
  Bytes pub = Octets(peer.get(), OSSL_PKEY_PARAM_PUB_KEY);
  std::fill(pub.begin(), pub.end() - 32, 0xff);
  ParamsPtr params = OctetParams({{OSSL_PKEY_PARAM_PUB_KEY, pub}});
  ASSERT_TRUE(params);
  ERR_clear_error();
  EXPECT_FALSE(
      FromData(kMlKem, kRequireAwslc, EVP_PKEY_PUBLIC_KEY, params.get()));
  EXPECT_FALSE(ProviderErrors(DrainErrors()).empty());

  PkeyCtxPtr ctx(EVP_PKEY_CTX_new_from_name(libctx(), kMlKem, kRequireAwslc));
  EVP_PKEY *raw = nullptr;
  ASSERT_TRUE(ctx);
  ASSERT_GT(EVP_PKEY_paramgen_init(ctx.get()), 0);
  ASSERT_GT(EVP_PKEY_paramgen(ctx.get(), &raw), 0);
  PkeyPtr server(raw);
  ERR_clear_error();
  EXPECT_FALSE(
      EVP_PKEY_set1_encoded_public_key(server.get(), pub.data(), pub.size()));
  EXPECT_FALSE(ProviderErrors(DrainErrors()).empty());
}

// The seed reaches AWS-LC: default expands it to the same key. A key from a
// caller's seed is never approved.
TEST_F(MlKemKeymgmtTest, SeededKeygenMatchesDefaultAndIsUnapproved) {
  UnapprovedCallCounter unapproved(libctx());
  const Bytes seed = Seed(0x5a);
  int indicator = -1;

  PkeyPtr ours = Generate(kRequireAwslc, &seed, kMlKem, &indicator);
  PkeyPtr theirs = Generate(kRequireDefault, &seed);
  ASSERT_TRUE(ours);
  ASSERT_TRUE(theirs);
  EXPECT_EQ(Octets(theirs.get(), OSSL_PKEY_PARAM_PUB_KEY),
            Octets(ours.get(), OSSL_PKEY_PARAM_PUB_KEY));
  EXPECT_EQ(seed, Octets(ours.get(), OSSL_PKEY_PARAM_ML_KEM_SEED));
  EXPECT_EQ(0, indicator);
  EXPECT_EQ(kFipsBuild, unapproved.count());

  indicator = -1;
  ASSERT_TRUE(Generate(kRequireAwslc, nullptr, kMlKem, &indicator));
  EXPECT_EQ(kFipsBuild, indicator);
  EXPECT_EQ(kFipsBuild, unapproved.count());
}

// FIPS 203 fixes the seed at 64 bytes, so another length is refused when it is
// set, not when the key is generated.
TEST_F(MlKemKeymgmtTest, RefusesSeedOfWrongLength) {
  PkeyCtxPtr ctx(EVP_PKEY_CTX_new_from_name(libctx(), kMlKem, kRequireAwslc));
  ASSERT_TRUE(ctx);
  ASSERT_GT(EVP_PKEY_keygen_init(ctx.get()), 0);
  for (size_t len : {size_t{0}, size_t{63}, size_t{65}}) {
    SCOPED_TRACE(len);
    Bytes seed(len, 0x5a);
    OSSL_PARAM params[] = {
        OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_ML_KEM_SEED,
                                          seed.data(), seed.size()),
        OSSL_PARAM_construct_end()};
    ERR_clear_error();
    EXPECT_FALSE(EVP_PKEY_CTX_set_params(ctx.get(), params));
    const std::vector<ErrorRecord> ours = ProviderErrors(DrainErrors());
    ASSERT_EQ(1u, ours.size());
    EXPECT_EQ(OSSL_PKEY_PARAM_ML_KEM_SEED, ours[0].data);
  }
}

}  // namespace
}  // namespace awslc_provider_test
