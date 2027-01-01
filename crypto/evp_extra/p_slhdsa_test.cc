// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <algorithm>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>

#include <gtest/gtest.h>

#include <openssl/bio.h>
#include <openssl/bytestring.h>
#include <openssl/digest.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/nid.h>
#include <openssl/pem.h>
#include <openssl/pkcs8.h>
#include <openssl/service_indicator.h>
#include <openssl/x509.h>

#include "../fipsmodule/slh_dsa/slh_dsa.h"
#include "../test/file_test.h"
#include "../test/test_util.h"

namespace {

struct SLHDSAEVPParamSet {
  const char name[16];
  int nid;
  // hash_nid is the RFC 9909 HashSLH-DSA NID for the parameter set.
  int hash_nid;
  size_t public_key_bytes;
  size_t private_key_bytes;
  size_t signature_bytes;
};

const SLHDSAEVPParamSet kParamSets[] = {
    {"SHAKE_128S", NID_SLH_DSA_SHAKE_128s, NID_SLH_DSA_SHAKE_128s_WITH_SHAKE128,
     SLHDSA_SHAKE_128S_PUBLIC_KEY_BYTES, SLHDSA_SHAKE_128S_PRIVATE_KEY_BYTES,
     SLHDSA_SHAKE_128S_SIGNATURE_BYTES},
    {"SHAKE_192S", NID_SLH_DSA_SHAKE_192s, NID_SLH_DSA_SHAKE_192s_WITH_SHAKE256,
     SLHDSA_SHAKE_192S_PUBLIC_KEY_BYTES, SLHDSA_SHAKE_192S_PRIVATE_KEY_BYTES,
     SLHDSA_SHAKE_192S_SIGNATURE_BYTES},
    {"SHAKE_256S", NID_SLH_DSA_SHAKE_256s, NID_SLH_DSA_SHAKE_256s_WITH_SHAKE256,
     SLHDSA_SHAKE_256S_PUBLIC_KEY_BYTES, SLHDSA_SHAKE_256S_PRIVATE_KEY_BYTES,
     SLHDSA_SHAKE_256S_SIGNATURE_BYTES},
};

class SLHDSAEVPTest : public testing::TestWithParam<SLHDSAEVPParamSet> {
 protected:
  int nid() const { return GetParam().nid; }
  int hash_nid() const { return GetParam().hash_nid; }

  // Signing is slow, and much slower under valgrind and SDE, so tests of the
  // API rather than of the parameter set sign with SLH-DSA-SHAKE-128s only.
  bool Is128s() const { return nid() == NID_SLH_DSA_SHAKE_128s; }

  const SLHDSA_PARAMS *params() const {
    return nid() == NID_SLH_DSA_SHAKE_128s   ? slh_dsa_shake_128s_params()
           : nid() == NID_SLH_DSA_SHAKE_192s ? slh_dsa_shake_192s_params()
                                             : slh_dsa_shake_256s_params();
  }

  // HashMD is the pre-hash function of the HashSLH-DSA key, from RFC 9909.
  const EVP_MD *HashMD() const {
    return nid() == NID_SLH_DSA_SHAKE_128s ? EVP_shake128() : EVP_shake256();
  }

  // GenerateKey returns a new key with NID |key_nid|, or |nid()| by default.
  bssl::UniquePtr<EVP_PKEY> GenerateKey(int key_nid = NID_undef) {
    bssl::UniquePtr<EVP_PKEY_CTX> ctx(
        EVP_PKEY_CTX_new_id(EVP_PKEY_PQDSA, nullptr));
    EVP_PKEY *pkey = nullptr;
    if (!ctx || !EVP_PKEY_keygen_init(ctx.get()) ||
        !EVP_PKEY_CTX_pqdsa_set_params(
            ctx.get(), key_nid == NID_undef ? nid() : key_nid) ||
        !EVP_PKEY_keygen(ctx.get(), &pkey)) {
      return nullptr;
    }
    return bssl::UniquePtr<EVP_PKEY>(pkey);
  }

  // CachedKey returns a key with NID |key_nid|, or |nid()| by default, that is
  // shared between tests. Key generation is slow, especially under valgrind, so
  // tests that need some key, rather than a new one, use this.
  bssl::UniquePtr<EVP_PKEY> CachedKey(int key_nid = NID_undef) {
    static std::map<int, bssl::UniquePtr<EVP_PKEY>> *cache =
        new std::map<int, bssl::UniquePtr<EVP_PKEY>>;
    const int cache_nid = key_nid == NID_undef ? nid() : key_nid;
    bssl::UniquePtr<EVP_PKEY> &cached = (*cache)[cache_nid];
    if (!cached) {
      cached = GenerateKey(cache_nid);
      if (!cached) {
        return nullptr;
      }
    }
    EVP_PKEY_up_ref(cached.get());
    return bssl::UniquePtr<EVP_PKEY>(cached.get());
  }

  // DigestSign signs |msg| with |EVP_DigestSign| and |ctx_str|, if not empty.
  static bool DigestSign(std::vector<uint8_t> *sig, EVP_PKEY *pkey,
                         const std::vector<uint8_t> &msg,
                         const std::vector<uint8_t> &ctx_str) {
    bssl::ScopedEVP_MD_CTX md_ctx;
    EVP_PKEY_CTX *pctx = nullptr;
    size_t sig_len = 0;
    if (!EVP_DigestSignInit(md_ctx.get(), &pctx, nullptr, nullptr, pkey) ||
        (!ctx_str.empty() && !EVP_PKEY_CTX_set1_signature_context_string(
                                 pctx, ctx_str.data(), ctx_str.size())) ||
        !EVP_DigestSign(md_ctx.get(), nullptr, &sig_len, msg.data(),
                        msg.size())) {
      return false;
    }
    sig->resize(sig_len);
    if (!EVP_DigestSign(md_ctx.get(), sig->data(), &sig_len, msg.data(),
                        msg.size())) {
      return false;
    }
    sig->resize(sig_len);
    return true;
  }

  static bool DigestVerify(const std::vector<uint8_t> &sig, EVP_PKEY *pkey,
                           const std::vector<uint8_t> &msg,
                           const std::vector<uint8_t> &ctx_str) {
    bssl::ScopedEVP_MD_CTX md_ctx;
    EVP_PKEY_CTX *pctx = nullptr;
    const bool ok =
        EVP_DigestVerifyInit(md_ctx.get(), &pctx, nullptr, nullptr, pkey) &&
        (ctx_str.empty() || EVP_PKEY_CTX_set1_signature_context_string(
                                pctx, ctx_str.data(), ctx_str.size())) &&
        EVP_DigestVerify(md_ctx.get(), sig.data(), sig.size(), msg.data(),
                         msg.size());
    ERR_clear_error();
    return ok;
  }

  // PrehashSign signs |digest| with |EVP_PKEY_sign| and |ctx_str|, if not
  // empty. If |md| is not NULL, it is set with |EVP_PKEY_CTX_set_signature_md|.
  static bool PrehashSign(std::vector<uint8_t> *sig, EVP_PKEY *pkey,
                          const std::vector<uint8_t> &digest,
                          const std::vector<uint8_t> &ctx_str,
                          const EVP_MD *md = nullptr) {
    bssl::UniquePtr<EVP_PKEY_CTX> pctx(EVP_PKEY_CTX_new(pkey, nullptr));
    size_t sig_len = 0;
    if (!pctx || !EVP_PKEY_sign_init(pctx.get()) ||
        (md != nullptr && !EVP_PKEY_CTX_set_signature_md(pctx.get(), md)) ||
        (!ctx_str.empty() && !EVP_PKEY_CTX_set1_signature_context_string(
                                 pctx.get(), ctx_str.data(), ctx_str.size())) ||
        !EVP_PKEY_sign(pctx.get(), nullptr, &sig_len, digest.data(),
                       digest.size())) {
      return false;
    }
    sig->resize(sig_len);
    if (!EVP_PKEY_sign(pctx.get(), sig->data(), &sig_len, digest.data(),
                       digest.size())) {
      return false;
    }
    sig->resize(sig_len);
    return true;
  }

  static bool PrehashVerify(const std::vector<uint8_t> &sig, EVP_PKEY *pkey,
                            const std::vector<uint8_t> &digest,
                            const std::vector<uint8_t> &ctx_str,
                            const EVP_MD *md = nullptr) {
    bssl::UniquePtr<EVP_PKEY_CTX> pctx(EVP_PKEY_CTX_new(pkey, nullptr));
    const bool ok =
        pctx && EVP_PKEY_verify_init(pctx.get()) &&
        (md == nullptr || EVP_PKEY_CTX_set_signature_md(pctx.get(), md)) &&
        (ctx_str.empty() || EVP_PKEY_CTX_set1_signature_context_string(
                                pctx.get(), ctx_str.data(), ctx_str.size())) &&
        EVP_PKEY_verify(pctx.get(), sig.data(), sig.size(), digest.data(),
                        digest.size());
    ERR_clear_error();
    return ok;
  }

  // Prehash returns SHAKE128(msg, 256) or SHAKE256(msg, 512).
  static std::vector<uint8_t> Prehash(const EVP_MD *md,
                                      const std::vector<uint8_t> &msg) {
    std::vector<uint8_t> digest(md == EVP_shake128() ? 32 : 64);
    bssl::ScopedEVP_MD_CTX md_ctx;
    EXPECT_TRUE(EVP_DigestInit(md_ctx.get(), md));
    EXPECT_TRUE(EVP_DigestUpdate(md_ctx.get(), msg.data(), msg.size()));
    EXPECT_TRUE(EVP_DigestFinalXOF(md_ctx.get(), digest.data(), digest.size()));
    return digest;
  }
};

INSTANTIATE_TEST_SUITE_P(
    All, SLHDSAEVPTest, testing::ValuesIn(kParamSets),
    [](const testing::TestParamInfo<SLHDSAEVPParamSet> &info) {
      return std::string(info.param.name);
    });

// DISABLED_SLHDSAEVPSlowTest holds the tests that generate keys or sign many
// times. They are disabled by default, and util/all_tests.json runs them
// natively, but not under valgrind or SDE, where they would take hours.
// |SLHDSAEVPTest| still signs with every parameter set, and with both kinds of
// key.
class DISABLED_SLHDSAEVPSlowTest : public SLHDSAEVPTest {};

INSTANTIATE_TEST_SUITE_P(
    All, DISABLED_SLHDSAEVPSlowTest, testing::ValuesIn(kParamSets),
    [](const testing::TestParamInfo<SLHDSAEVPParamSet> &info) {
      return std::string(info.param.name);
    });

TEST_P(SLHDSAEVPTest, KeyGen) {
  bssl::UniquePtr<EVP_PKEY> pkey = GenerateKey();
  ASSERT_TRUE(pkey);
  EXPECT_EQ(EVP_PKEY_id(pkey.get()), EVP_PKEY_PQDSA);
  EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pkey.get()), nid());
  EXPECT_EQ(EVP_PKEY_size(pkey.get()), (int)GetParam().signature_bytes);
  EXPECT_EQ(EVP_PKEY_bits(pkey.get()), 8 * (int)GetParam().public_key_bytes);

  size_t len;
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), nullptr, &len));
  EXPECT_EQ(len, GetParam().public_key_bytes);
  ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), nullptr, &len));
  EXPECT_EQ(len, GetParam().private_key_bytes);

  // Two key pairs differ.
  bssl::UniquePtr<EVP_PKEY> pkey2 = GenerateKey();
  ASSERT_TRUE(pkey2);
  EXPECT_EQ(EVP_PKEY_cmp(pkey.get(), pkey2.get()), 0);
  EXPECT_EQ(EVP_PKEY_cmp(pkey.get(), pkey.get()), 1);
}

// A generated key's PKCS #8 encoding parses back to the same key.
TEST_P(SLHDSAEVPTest, MarshalPrivateKey) {
  bssl::UniquePtr<EVP_PKEY> pkey = CachedKey();
  ASSERT_TRUE(pkey);
  bssl::ScopedCBB cbb;
  ASSERT_TRUE(CBB_init(cbb.get(), 0));
  ASSERT_TRUE(EVP_marshal_private_key(cbb.get(), pkey.get()));
  uint8_t *der;
  size_t der_len;
  ASSERT_TRUE(CBB_finish(cbb.get(), &der, &der_len));
  bssl::UniquePtr<uint8_t> free_der(der);

  CBS cbs;
  CBS_init(&cbs, der, der_len);
  bssl::UniquePtr<EVP_PKEY> parsed(EVP_parse_private_key(&cbs));
  ASSERT_TRUE(parsed);
  EXPECT_EQ(CBS_len(&cbs), 0u);
  EXPECT_EQ(EVP_PKEY_cmp(pkey.get(), parsed.get()), 1);

  std::vector<uint8_t> priv(GetParam().private_key_bytes),
      parsed_priv(GetParam().private_key_bytes);
  size_t len = priv.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), priv.data(), &len));
  len = parsed_priv.size();
  ASSERT_TRUE(
      EVP_PKEY_get_raw_private_key(parsed.get(), parsed_priv.data(), &len));
  EXPECT_EQ(Bytes(priv), Bytes(parsed_priv));
}

TEST_P(DISABLED_SLHDSAEVPSlowTest, RawKeys) {
  bssl::UniquePtr<EVP_PKEY> pkey = GenerateKey();
  ASSERT_TRUE(pkey);
  std::vector<uint8_t> pk(GetParam().public_key_bytes);
  std::vector<uint8_t> sk(GetParam().private_key_bytes);
  size_t len = pk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
  len = sk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), sk.data(), &len));

  bssl::UniquePtr<EVP_PKEY> pub(
      EVP_PKEY_pqdsa_new_raw_public_key(nid(), pk.data(), pk.size()));
  ASSERT_TRUE(pub);
  EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pub.get()), nid());
  EXPECT_EQ(EVP_PKEY_cmp(pkey.get(), pub.get()), 1);
  EXPECT_FALSE(EVP_PKEY_get_raw_private_key(pub.get(), nullptr, &len));
  ERR_clear_error();

  bssl::UniquePtr<EVP_PKEY> priv(
      EVP_PKEY_pqdsa_new_raw_private_key(nid(), sk.data(), sk.size()));
  ASSERT_TRUE(priv);
  EXPECT_EQ(EVP_PKEY_cmp(pkey.get(), priv.get()), 1);
  std::vector<uint8_t> sk2(sk.size());
  len = sk2.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_private_key(priv.get(), sk2.data(), &len));
  EXPECT_EQ(Bytes(sk2), Bytes(sk));

  // A public key cannot sign.
  std::vector<uint8_t> sig;
  EXPECT_FALSE(DigestSign(&sig, pub.get(), {1, 2, 3}, {}));
  ERR_clear_error();

  // A private key whose PK.root does not match SK.seed and PK.seed is rejected.
  // SK.prf is not bound by PK.root, so changing it gives a different, valid
  // key.
  const size_t n = pk.size() / 2;
  for (size_t offset : {size_t{0}, 2 * n, 3 * n, 4 * n - 1}) {
    SCOPED_TRACE(offset);
    ERR_clear_error();
    std::vector<uint8_t> bad = sk;
    bad[offset] ^= 1;
    EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(
        EVP_PKEY_pqdsa_new_raw_private_key(nid(), bad.data(), bad.size())));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_PRIVATE_KEY));
  }
  std::vector<uint8_t> other_prf = sk;
  other_prf[n] ^= 1;
  EXPECT_TRUE(bssl::UniquePtr<EVP_PKEY>(EVP_PKEY_pqdsa_new_raw_private_key(
      nid(), other_prf.data(), other_prf.size())));

  // Wrong lengths, NULL input, and unsupported parameter sets.
  EXPECT_FALSE(
      EVP_PKEY_pqdsa_new_raw_public_key(nid(), pk.data(), pk.size() - 1));
  ERR_clear_error();
  EXPECT_FALSE(
      EVP_PKEY_pqdsa_new_raw_private_key(nid(), sk.data(), sk.size() + 1));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_BUFFER_SIZE));
  EXPECT_FALSE(EVP_PKEY_pqdsa_new_raw_public_key(nid(), nullptr, pk.size()));
  EXPECT_FALSE(
      EVP_PKEY_pqdsa_new_raw_public_key(NID_MLDSA44, pk.data(), pk.size()));
  ERR_clear_error();
}

TEST_P(SLHDSAEVPTest, PureSignVerify) {
  bssl::UniquePtr<EVP_PKEY> pkey = CachedKey();
  ASSERT_TRUE(pkey);
  const std::vector<uint8_t> msg = {'S', 'L', 'H', '-', 'D', 'S', 'A'};
  const std::vector<uint8_t> ctx_str = {'c', 't', 'x'};

  std::vector<uint8_t> sig;
  ASSERT_TRUE(DigestSign(&sig, pkey.get(), msg, ctx_str));
  EXPECT_EQ(sig.size(), GetParam().signature_bytes);
  EXPECT_TRUE(DigestVerify(sig, pkey.get(), msg, ctx_str));


  // The EVP signature is a FIPS 205 pure signature.
  std::vector<uint8_t> pk(GetParam().public_key_bytes);
  size_t len = pk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
  EXPECT_TRUE(slh_dsa_verify(params(), sig.data(), sig.size(), pk.data(),
                             pk.size(), msg.data(), msg.size(), ctx_str.data(),
                             ctx_str.size()));

  // The wrong message or context fails.
  EXPECT_FALSE(DigestVerify(sig, pkey.get(), {'x'}, ctx_str));
  EXPECT_FALSE(DigestVerify(sig, pkey.get(), msg, {}));

  // A verification-only key works.
  bssl::UniquePtr<EVP_PKEY> pub(
      EVP_PKEY_pqdsa_new_raw_public_key(nid(), pk.data(), pk.size()));
  ASSERT_TRUE(pub);
  EXPECT_TRUE(DigestVerify(sig, pub.get(), msg, ctx_str));
}

// A HashSLH-DSA key (RFC 9909) signs with HashSLH-DSA through both
// |EVP_DigestSign| and |EVP_PKEY_sign|, and only with its pre-hash function.
TEST_P(SLHDSAEVPTest, HashSLHDSAKey) {
  bssl::UniquePtr<EVP_PKEY> pkey = CachedKey(hash_nid());
  ASSERT_TRUE(pkey);
  EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pkey.get()), hash_nid());
  EXPECT_EQ(EVP_PKEY_size(pkey.get()), (int)GetParam().signature_bytes);
  std::vector<uint8_t> pk(GetParam().public_key_bytes);
  std::vector<uint8_t> sk(GetParam().private_key_bytes);
  size_t len = pk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
  len = sk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), sk.data(), &len));
  const std::vector<uint8_t> msg = {'R', 'F', 'C', '9', '9', '0', '9'};
  const std::vector<uint8_t> ctx_str = {'c', 't', 'x'};
  const int hash = EVP_MD_type(HashMD());

  // |EVP_DigestSign| is HashSLH-DSA with the key's pre-hash function.
  std::vector<uint8_t> sig;
  ASSERT_TRUE(DigestSign(&sig, pkey.get(), msg, ctx_str));
  EXPECT_EQ(sig.size(), GetParam().signature_bytes);
  EXPECT_TRUE(DigestVerify(sig, pkey.get(), msg, ctx_str));
  EXPECT_TRUE(slh_dsa_prehash_verify(
      params(), sig.data(), sig.size(), pk.data(), pk.size(), hash, msg.data(),
      msg.size(), ctx_str.data(), ctx_str.size()));
  EXPECT_FALSE(slh_dsa_verify(params(), sig.data(), sig.size(), pk.data(),
                              pk.size(), msg.data(), msg.size(), ctx_str.data(),
                              ctx_str.size()));
  EXPECT_FALSE(DigestVerify(sig, pkey.get(), msg, {}));
  EXPECT_FALSE(DigestVerify(sig, pkey.get(), {'x'}, ctx_str));
  const std::vector<uint8_t> digest = Prehash(HashMD(), msg);
  EXPECT_TRUE(PrehashVerify(sig, pkey.get(), digest, ctx_str));
  const std::vector<uint8_t> first_sig = sig;


  // The digest must have the length of the key's pre-hash function, for both
  // signing and verification.
  std::vector<uint8_t> short_digest(digest.begin(), digest.end() - 1);
  ERR_clear_error();
  EXPECT_FALSE(PrehashSign(&sig, pkey.get(), short_digest, ctx_str));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_BUFFER_SIZE));
  bssl::UniquePtr<EVP_PKEY_CTX> vctx(EVP_PKEY_CTX_new(pkey.get(), nullptr));
  ASSERT_TRUE(vctx);
  ASSERT_TRUE(EVP_PKEY_verify_init(vctx.get()));
  EXPECT_FALSE(EVP_PKEY_verify(vctx.get(), sig.data(), sig.size(),
                               short_digest.data(), short_digest.size()));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_BUFFER_SIZE));

  // The key's pre-hash function can be read back, and no other can be set.
  const EVP_MD *md = nullptr;
  ASSERT_TRUE(EVP_PKEY_CTX_get_signature_md(vctx.get(), &md));
  EXPECT_EQ(md, HashMD());
  const EVP_MD *other =
      HashMD() == EVP_shake128() ? EVP_shake256() : EVP_shake128();
  for (const EVP_MD *bad : {other, EVP_sha256(), EVP_sha512()}) {
    EXPECT_FALSE(EVP_PKEY_CTX_set_signature_md(vctx.get(), bad));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_DIGEST_TYPE));
    bssl::ScopedEVP_MD_CTX md_ctx;
    EXPECT_FALSE(
        EVP_DigestSignInit(md_ctx.get(), nullptr, bad, nullptr, pkey.get()));
    ERR_clear_error();
  }


  // Raw keys keep the NID. The same bytes as a pure SLH-DSA key are a different
  // key, which does not verify HashSLH-DSA signatures.
  bssl::UniquePtr<EVP_PKEY> pub(
      EVP_PKEY_pqdsa_new_raw_public_key(hash_nid(), pk.data(), pk.size()));
  ASSERT_TRUE(pub);
  EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pub.get()), hash_nid());
  EXPECT_EQ(EVP_PKEY_cmp(pub.get(), pkey.get()), 1);
  EXPECT_TRUE(DigestVerify(first_sig, pub.get(), msg, ctx_str));
  bssl::UniquePtr<EVP_PKEY> priv(
      EVP_PKEY_pqdsa_new_raw_private_key(hash_nid(), sk.data(), sk.size()));
  ASSERT_TRUE(priv);
  EXPECT_EQ(EVP_PKEY_pqdsa_get_type(priv.get()), hash_nid());
  bssl::UniquePtr<EVP_PKEY> pure(
      EVP_PKEY_pqdsa_new_raw_public_key(nid(), pk.data(), pk.size()));
  ASSERT_TRUE(pure);
  EXPECT_EQ(EVP_PKEY_cmp(pure.get(), pkey.get()), 0);
  EXPECT_FALSE(DigestVerify(first_sig, pure.get(), msg, ctx_str));
  ERR_clear_error();
}

// Signing is hedged, so signing twice gives different signatures.
TEST_P(DISABLED_SLHDSAEVPSlowTest, Hedged) {
  if (!Is128s()) {
    GTEST_SKIP() << "Signing is slow; SLH-DSA-SHAKE-128s covers this";
  }
  bssl::UniquePtr<EVP_PKEY> pkey = GenerateKey();
  ASSERT_TRUE(pkey);
  const std::vector<uint8_t> msg = {'h', 'e', 'd', 'g', 'e', 'd'};
  std::vector<uint8_t> sig1, sig2;
  ASSERT_TRUE(DigestSign(&sig1, pkey.get(), msg, {}));
  ASSERT_TRUE(DigestSign(&sig2, pkey.get(), msg, {}));
  EXPECT_NE(Bytes(sig1), Bytes(sig2));
  EXPECT_TRUE(DigestVerify(sig2, pkey.get(), msg, {}));
}

// A HashSLH-DSA key also signs a digest with |EVP_PKEY_sign|, and signs a
// message when |EVP_DigestSignInit| names its pre-hash function.
TEST_P(DISABLED_SLHDSAEVPSlowTest, HashSLHDSAKeySigning) {
  if (!Is128s()) {
    GTEST_SKIP() << "Signing is slow; SLH-DSA-SHAKE-128s covers this";
  }
  bssl::UniquePtr<EVP_PKEY> pkey = GenerateKey(hash_nid());
  ASSERT_TRUE(pkey);
  const std::vector<uint8_t> msg = {'R', 'F', 'C', '9', '9', '0', '9'};
  const std::vector<uint8_t> ctx_str = {'c', 't', 'x'};
  const std::vector<uint8_t> digest = Prehash(HashMD(), msg);

  // |EVP_PKEY_sign| produces the same kind of signature as |EVP_DigestSign|,
  // with or without the key's own pre-hash function set.
  std::vector<uint8_t> sig;
  ASSERT_TRUE(PrehashSign(&sig, pkey.get(), digest, ctx_str));
  EXPECT_TRUE(DigestVerify(sig, pkey.get(), msg, ctx_str));
  EXPECT_TRUE(PrehashVerify(sig, pkey.get(), digest, ctx_str, HashMD()));
  ASSERT_TRUE(PrehashSign(&sig, pkey.get(), digest, ctx_str, HashMD()));
  EXPECT_TRUE(DigestVerify(sig, pkey.get(), msg, ctx_str));
  EXPECT_FALSE(PrehashVerify(sig, pkey.get(), digest, {}));

  bssl::ScopedEVP_MD_CTX md_ctx;
  ASSERT_TRUE(
      EVP_DigestSignInit(md_ctx.get(), nullptr, HashMD(), nullptr, pkey.get()));
  size_t sig_len = sig.size();
  ASSERT_TRUE(EVP_DigestSign(md_ctx.get(), sig.data(), &sig_len, msg.data(),
                             msg.size()));
  EXPECT_TRUE(DigestVerify(sig, pkey.get(), msg, {}));
}

TEST_P(SLHDSAEVPTest, InvalidUse) {
  // Parameters can only be set on an SLH-DSA context without a key.
  bssl::UniquePtr<EVP_PKEY_CTX> ctx(
      EVP_PKEY_CTX_new_id(EVP_PKEY_PQDSA, nullptr));
  ASSERT_TRUE(ctx);
  ASSERT_TRUE(EVP_PKEY_keygen_init(ctx.get()));
  // NID_MLDSA44 is a valid PQDSA parameter set, so use a NID that is
  // not a PQDSA algorithm.
  EXPECT_FALSE(EVP_PKEY_CTX_pqdsa_set_params(ctx.get(), NID_shake256));
  EXPECT_FALSE(EVP_PKEY_CTX_pqdsa_set_params(ctx.get(), NID_undef));
  EVP_PKEY *pkey = nullptr;
  EXPECT_FALSE(EVP_PKEY_keygen(ctx.get(), &pkey));  // No parameters set.
  bssl::UniquePtr<EVP_PKEY_CTX> ed_ctx(
      EVP_PKEY_CTX_new_id(EVP_PKEY_ED25519, nullptr));
  ASSERT_TRUE(ed_ctx);
  EXPECT_FALSE(EVP_PKEY_CTX_pqdsa_set_params(ed_ctx.get(), nid()));

  bssl::UniquePtr<EVP_PKEY> key = CachedKey();
  ASSERT_TRUE(key);
  bssl::UniquePtr<EVP_PKEY_CTX> key_ctx(EVP_PKEY_CTX_new(key.get(), nullptr));
  ASSERT_TRUE(key_ctx);
  EXPECT_FALSE(EVP_PKEY_CTX_pqdsa_set_params(key_ctx.get(), nid()));

  // A pure SLH-DSA key takes no digest, at initialization.
  for (const EVP_MD *md : {EVP_sha256(), EVP_shake128(), EVP_shake256()}) {
    SCOPED_TRACE(EVP_MD_name(md));
    ERR_clear_error();
    bssl::ScopedEVP_MD_CTX md_ctx;
    EXPECT_FALSE(
        EVP_DigestSignInit(md_ctx.get(), nullptr, md, nullptr, key.get()));
    // As for ML-DSA, a pure key does not support the command.
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_COMMAND_NOT_SUPPORTED));
    bssl::ScopedEVP_MD_CTX verify_ctx;
    EXPECT_FALSE(EVP_DigestVerifyInit(verify_ctx.get(), nullptr, md, nullptr,
                                      key.get()));
  }

  // Nor does it support |EVP_PKEY_sign| or |EVP_PKEY_verify| (RFC 9909,
  // Section 8).
  const std::vector<uint8_t> digest = Prehash(EVP_shake256(), {1, 2, 3});
  std::vector<uint8_t> sig(GetParam().signature_bytes);
  size_t sig_len = sig.size();
  ERR_clear_error();
  ASSERT_TRUE(EVP_PKEY_sign_init(key_ctx.get()));
  EXPECT_FALSE(EVP_PKEY_sign(key_ctx.get(), nullptr, &sig_len, digest.data(),
                             digest.size()));
  EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_EVP,
                          EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE));
  EXPECT_FALSE(EVP_PKEY_sign(key_ctx.get(), sig.data(), &sig_len, digest.data(),
                             digest.size()));
  EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_EVP,
                          EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE));
  ASSERT_TRUE(EVP_PKEY_verify_init(key_ctx.get()));
  EXPECT_FALSE(EVP_PKEY_verify(key_ctx.get(), sig.data(), sig.size(),
                               digest.data(), digest.size()));
  EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_EVP,
                          EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE));
  // As for ML-DSA, a pure key has no signature digest to report.
  const EVP_MD *md = EVP_sha256();
  ERR_clear_error();
  EXPECT_FALSE(EVP_PKEY_CTX_get_signature_md(key_ctx.get(), &md));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_COMMAND_NOT_SUPPORTED));
  EXPECT_EQ(md, EVP_sha256());

  // Context strings are limited to 255 bytes.
  ASSERT_TRUE(EVP_PKEY_sign_init(key_ctx.get()));
  std::vector<uint8_t> long_ctx(256, 'c');
  EXPECT_FALSE(EVP_PKEY_CTX_set1_signature_context_string(
      key_ctx.get(), long_ctx.data(), long_ctx.size()));

  // Other key types are not SLH-DSA keys.
  bssl::UniquePtr<EVP_PKEY_CTX> ed_keygen(
      EVP_PKEY_CTX_new_id(EVP_PKEY_ED25519, nullptr));
  EVP_PKEY *ed_key = nullptr;
  ASSERT_TRUE(EVP_PKEY_keygen_init(ed_keygen.get()));
  ASSERT_TRUE(EVP_PKEY_keygen(ed_keygen.get(), &ed_key));
  bssl::UniquePtr<EVP_PKEY> ed_owner(ed_key);
  EXPECT_EQ(EVP_PKEY_pqdsa_get_type(ed_key), NID_undef);
  // |EVP_PKEY_pqdsa_get_type| does not accept NULL.
  ERR_clear_error();

  // SLH-DSA keys are PQDSA keys, and are not ML-KEM keys. The
  // |EVP_PKEY_CTX_pqdsa_set_params| call on an ML-KEM context is not tested:
  // it does not check the context's key type (a known bug, fixed separately).
  EXPECT_EQ(EVP_PKEY_id(key.get()), EVP_PKEY_PQDSA);
  EXPECT_EQ(EVP_PKEY_pqdsa_get_type(key.get()), nid());
  EXPECT_EQ(EVP_PKEY_kem_get_type(key.get()), 0);
  ERR_clear_error();
}

// The NIST ACVP pure and HashSLH-DSA signature verification vectors, through
// EVP.
TEST_P(SLHDSAEVPTest, ACVPSigVer) {
  const std::string path =
      std::string("crypto/fipsmodule/slh_dsa/kat/SLHDSA_") + GetParam().name +
      "_ACVP_sigVer.txt";
  FileTestGTest(path.c_str(), [&](FileTest *t) {
    std::string tc_id, iface, result;
    std::vector<uint8_t> pk, msg, ctx_str, sig;
    ASSERT_TRUE(t->GetAttribute(&tc_id, "tcId"));
    ASSERT_TRUE(t->GetAttribute(&iface, "interface"));
    ASSERT_TRUE(t->GetBytes(&pk, "pk"));
    ASSERT_TRUE(t->GetBytes(&msg, "msg"));
    if (iface != "internal") {
      ASSERT_TRUE(t->GetBytes(&ctx_str, "ctx"));
    }
    ASSERT_TRUE(t->GetBytes(&sig, "sig"));
    ASSERT_TRUE(t->GetAttribute(&result, "result"));
    if (iface == "internal") {
      return;  // The internal interface is not reachable through EVP.
    }

    bssl::UniquePtr<EVP_PKEY> pub(
        EVP_PKEY_pqdsa_new_raw_public_key(nid(), pk.data(), pk.size()));
    ASSERT_TRUE(pub);
    if (iface == "pure") {
      EXPECT_EQ(DigestVerify(sig, pub.get(), msg, ctx_str), result == "pass");
      return;
    }
    // A pure SLH-DSA key never verifies a HashSLH-DSA signature.
    EXPECT_FALSE(DigestVerify(sig, pub.get(), msg, ctx_str));
    std::string hash;
    ASSERT_TRUE(t->GetAttribute(&hash, "hash"));
    ASSERT_TRUE(hash == "SHAKE-128" || hash == "SHAKE-256");
    const EVP_MD *md = hash == "SHAKE-128" ? EVP_shake128() : EVP_shake256();
    if (md != HashMD()) {
      return;  // No HashSLH-DSA key has this pre-hash function.
    }
    bssl::UniquePtr<EVP_PKEY> hash_pub(
        EVP_PKEY_pqdsa_new_raw_public_key(hash_nid(), pk.data(), pk.size()));
    ASSERT_TRUE(hash_pub);
    EXPECT_EQ(DigestVerify(sig, hash_pub.get(), msg, ctx_str),
              result == "pass");
    EXPECT_EQ(PrehashVerify(sig, hash_pub.get(), Prehash(md, msg), ctx_str),
              result == "pass");
  });
}

// Every NIST ACVP pure signature generation vector, and every pre-hash one with
// an RFC 9909 pre-hash function, verifies through EVP. No signing is needed.
// Importing a private key regenerates PK.root, which is slow, so only the first
// few keys are imported as private keys.
TEST_P(SLHDSAEVPTest, ACVPSigGenVerify) {
  const std::string path =
      std::string("crypto/fipsmodule/slh_dsa/kat/SLHDSA_") + GetParam().name +
      "_ACVP_sigGen.txt";
  size_t private_imports = 0;
  // import_key imports |sk| with |key_nid|, as a private key for the first few
  // calls and as the public key it contains after that.
  auto import_key = [&](int key_nid, const std::vector<uint8_t> &sk) {
    if (private_imports++ < 2) {
      return bssl::UniquePtr<EVP_PKEY>(
          EVP_PKEY_pqdsa_new_raw_private_key(key_nid, sk.data(), sk.size()));
    }
    const size_t pk_len = GetParam().public_key_bytes;
    return bssl::UniquePtr<EVP_PKEY>(EVP_PKEY_pqdsa_new_raw_public_key(
        key_nid, sk.data() + sk.size() - pk_len, pk_len));
  };
  FileTestGTest(path.c_str(), [&](FileTest *t) {
    std::string tc_id, iface, hash;
    std::vector<uint8_t> sk, msg, ctx_str, addrnd, sig;
    ASSERT_TRUE(t->GetAttribute(&tc_id, "tcId"));
    ASSERT_TRUE(t->GetAttribute(&iface, "interface"));
    ASSERT_TRUE(t->GetBytes(&sk, "sk"));
    ASSERT_TRUE(t->GetBytes(&msg, "msg"));
    if (iface != "internal") {
      ASSERT_TRUE(t->GetBytes(&ctx_str, "ctx"));
    }
    if (iface == "prehash") {
      ASSERT_TRUE(t->GetAttribute(&hash, "hash"));
    }
    ASSERT_TRUE(t->GetBytes(&addrnd, "addrnd"));
    ASSERT_TRUE(t->GetBytes(&sig, "sig"));
    if (iface == "internal") {
      return;  // The internal interface is not reachable through EVP.
    }

    bssl::UniquePtr<EVP_PKEY> key = import_key(nid(), sk);
    ASSERT_TRUE(key);
    std::vector<uint8_t> pk(GetParam().public_key_bytes);
    size_t len = pk.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_public_key(key.get(), pk.data(), &len));
    EXPECT_EQ(Bytes(pk), Bytes(sk.data() + sk.size() - pk.size(), pk.size()));

    // A pure SLH-DSA key verifies only the pure vectors.
    EXPECT_EQ(DigestVerify(sig, key.get(), msg, ctx_str), iface == "pure");
    if (iface == "pure") {
      return;
    }
    ASSERT_TRUE(hash == "SHAKE-128" || hash == "SHAKE-256");
    const EVP_MD *md = hash == "SHAKE-128" ? EVP_shake128() : EVP_shake256();
    if (md != HashMD()) {
      return;  // No HashSLH-DSA key has this pre-hash function.
    }
    bssl::UniquePtr<EVP_PKEY> hash_key = import_key(hash_nid(), sk);
    ASSERT_TRUE(hash_key);
    EXPECT_TRUE(DigestVerify(sig, hash_key.get(), msg, ctx_str));
    EXPECT_TRUE(PrehashVerify(sig, hash_key.get(), Prehash(md, msg), ctx_str));
  });
}

TEST_P(DISABLED_SLHDSAEVPSlowTest, ContextString) {
  bssl::UniquePtr<EVP_PKEY> pkey = GenerateKey();
  ASSERT_TRUE(pkey);
  const std::vector<uint8_t> ctx_str = {'c', 't', 'x'};
  bssl::UniquePtr<EVP_PKEY_CTX> pctx(EVP_PKEY_CTX_new(pkey.get(), nullptr));
  ASSERT_TRUE(pctx);
  ASSERT_TRUE(EVP_PKEY_sign_init(pctx.get()));

  // A new context has no context string. Setting one copies it.
  const uint8_t *got = ctx_str.data();
  size_t got_len = 1;
  ASSERT_TRUE(EVP_PKEY_CTX_get0_signature_context(pctx.get(), &got, &got_len));
  EXPECT_EQ(got, nullptr);
  EXPECT_EQ(got_len, 0u);
  ASSERT_TRUE(EVP_PKEY_CTX_set1_signature_context_string(
      pctx.get(), ctx_str.data(), ctx_str.size()));
  ASSERT_TRUE(EVP_PKEY_CTX_get0_signature_context(pctx.get(), &got, &got_len));
  EXPECT_NE(got, ctx_str.data());
  EXPECT_EQ(Bytes(got, got_len), Bytes(ctx_str));

  // A copy of the context keeps it.
  bssl::UniquePtr<EVP_PKEY_CTX> dup(EVP_PKEY_CTX_dup(pctx.get()));
  ASSERT_TRUE(dup);
  ASSERT_TRUE(EVP_PKEY_CTX_get0_signature_context(dup.get(), &got, &got_len));
  EXPECT_EQ(Bytes(got, got_len), Bytes(ctx_str));

  // An empty string clears it, a NULL non-empty one is invalid, and the old
  // name of the setter works.
  ASSERT_TRUE(
      EVP_PKEY_CTX_set1_signature_context_string(pctx.get(), nullptr, 0));
  ASSERT_TRUE(EVP_PKEY_CTX_get0_signature_context(pctx.get(), &got, &got_len));
  EXPECT_EQ(got, nullptr);
  EXPECT_EQ(got_len, 0u);
  ERR_clear_error();
  EXPECT_FALSE(
      EVP_PKEY_CTX_set1_signature_context_string(pctx.get(), nullptr, 5));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_PARAMETERS));
  ASSERT_TRUE(EVP_PKEY_CTX_set_signature_context(pctx.get(), ctx_str.data(),
                                                 ctx_str.size()));

  // Verification contexts take one too, of up to 255 bytes.
  bssl::UniquePtr<EVP_PKEY_CTX> vctx(EVP_PKEY_CTX_new(pkey.get(), nullptr));
  ASSERT_TRUE(vctx);
  ASSERT_TRUE(EVP_PKEY_verify_init(vctx.get()));
  const std::vector<uint8_t> longest(SLHDSA_MAX_CONTEXT_BYTES, 'c');
  EXPECT_TRUE(EVP_PKEY_CTX_set1_signature_context_string(
      vctx.get(), longest.data(), longest.size()));
  EXPECT_FALSE(EVP_PKEY_CTX_set1_signature_context_string(
      vctx.get(), longest.data(), longest.size() + 1));
  ERR_clear_error();

  if (!Is128s()) {
    return;  // Signing is slow; SLH-DSA-SHAKE-128s covers the rest.
  }
  // A copy of an |EVP_MD_CTX| signs with the context string.
  const std::vector<uint8_t> msg = {'m', 's', 'g'};
  bssl::ScopedEVP_MD_CTX md_ctx;
  EVP_PKEY_CTX *sign_ctx = nullptr;
  ASSERT_TRUE(EVP_DigestSignInit(md_ctx.get(), &sign_ctx, nullptr, nullptr,
                                 pkey.get()));
  ASSERT_TRUE(EVP_PKEY_CTX_set1_signature_context_string(
      sign_ctx, ctx_str.data(), ctx_str.size()));
  bssl::ScopedEVP_MD_CTX copy;
  ASSERT_TRUE(EVP_MD_CTX_copy_ex(copy.get(), md_ctx.get()));
  std::vector<uint8_t> sig(GetParam().signature_bytes);
  size_t sig_len = sig.size();
  ASSERT_TRUE(
      EVP_DigestSign(copy.get(), sig.data(), &sig_len, msg.data(), msg.size()));
  EXPECT_TRUE(DigestVerify(sig, pkey.get(), msg, ctx_str));
  EXPECT_FALSE(DigestVerify(sig, pkey.get(), msg, {'c', 't', 'y'}));
}

TEST_P(SLHDSAEVPTest, RawKeyErrors) {
  bssl::UniquePtr<EVP_PKEY> pkey = CachedKey();
  ASSERT_TRUE(pkey);
  std::vector<uint8_t> pk(GetParam().public_key_bytes);
  std::vector<uint8_t> sk(GetParam().private_key_bytes);
  size_t len = pk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
  len = sk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), sk.data(), &len));
  const size_t n = pk.size() / 2;

  // Wrong lengths, including a 3n-byte seed, and NULL input.
  for (int key_nid : {nid(), hash_nid()}) {
    SCOPED_TRACE(key_nid);
    for (size_t bad_len : {pk.size() - 1, pk.size() + 1}) {
      ERR_clear_error();
      EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(
          EVP_PKEY_pqdsa_new_raw_public_key(key_nid, sk.data(), bad_len)));
      EXPECT_TRUE(
          ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_BUFFER_SIZE));
    }
    for (size_t bad_len : {sk.size() - 1, sk.size() + 1, 3 * n}) {
      std::vector<uint8_t> in(sk.size() + 1);
      ERR_clear_error();
      EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(
          EVP_PKEY_pqdsa_new_raw_private_key(key_nid, in.data(), bad_len)));
      EXPECT_TRUE(
          ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_BUFFER_SIZE));
    }
    ERR_clear_error();
    EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(
        EVP_PKEY_pqdsa_new_raw_private_key(key_nid, nullptr, sk.size())));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, ERR_R_PASSED_NULL_PARAMETER));
  }

  // NIDs that are not SLH-DSA algorithms.
  // There is no NID_SLHDSA, and NID_MLDSA44 is a PQDSA algorithm,
  // tested below.
  for (int bad_nid : {NID_undef, NID_shake256}) {
    SCOPED_TRACE(bad_nid);
    ERR_clear_error();
    EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(
        EVP_PKEY_pqdsa_new_raw_public_key(bad_nid, pk.data(), pk.size())));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_UNSUPPORTED_ALGORITHM));
    EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(
        EVP_PKEY_pqdsa_new_raw_private_key(bad_nid, sk.data(), sk.size())));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_UNSUPPORTED_ALGORITHM));
  }

  // An ML-DSA NID is a PQDSA algorithm, so SLH-DSA keys have the
  // wrong length for it.
  ERR_clear_error();
  EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(
      EVP_PKEY_pqdsa_new_raw_public_key(NID_MLDSA44, pk.data(), pk.size())));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_BUFFER_SIZE));

  // Output buffers that are too small, or larger than needed.
  std::vector<uint8_t> buf(sk.size() + 10);
  len = pk.size() - 1;
  ERR_clear_error();
  EXPECT_FALSE(EVP_PKEY_get_raw_public_key(pkey.get(), buf.data(), &len));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_BUFFER_TOO_SMALL));
  len = sk.size() - 1;
  EXPECT_FALSE(EVP_PKEY_get_raw_private_key(pkey.get(), buf.data(), &len));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_BUFFER_TOO_SMALL));
  len = buf.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), buf.data(), &len));
  EXPECT_EQ(len, pk.size());
  len = buf.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), buf.data(), &len));
  EXPECT_EQ(len, sk.size());

  // A public key has no private key, and no key has a seed form.
  bssl::UniquePtr<EVP_PKEY> pub(
      EVP_PKEY_pqdsa_new_raw_public_key(nid(), pk.data(), pk.size()));
  ASSERT_TRUE(pub);
  len = buf.size();
  EXPECT_FALSE(EVP_PKEY_get_raw_private_key(pub.get(), buf.data(), &len));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_NOT_A_PRIVATE_KEY));
  len = buf.size();
  EXPECT_FALSE(EVP_PKEY_get_private_seed(pkey.get(), buf.data(), &len));
  EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_EVP,
                          EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE));

  // The generic raw-key functions do not create SLH-DSA keys, which need a NID.
  EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(EVP_PKEY_new_raw_public_key(
      EVP_PKEY_PQDSA, nullptr, pk.data(), pk.size())));
  EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(EVP_PKEY_new_raw_private_key(
      EVP_PKEY_PQDSA, nullptr, sk.data(), sk.size())));
  ERR_clear_error();
}

TEST_P(DISABLED_SLHDSAEVPSlowTest, SignVerifyErrors) {
  if (!Is128s()) {
    GTEST_SKIP() << "Signing is slow; SLH-DSA-SHAKE-128s covers this";
  }
  const std::vector<uint8_t> msg = {'e', 'r', 'r'};
  for (int key_nid : {nid(), hash_nid()}) {
    SCOPED_TRACE(key_nid);
    bssl::UniquePtr<EVP_PKEY> key = GenerateKey(key_nid);
    ASSERT_TRUE(key);
    std::vector<uint8_t> sig;
    ASSERT_TRUE(DigestSign(&sig, key.get(), msg, {}));
    std::vector<uint8_t> pk(GetParam().public_key_bytes);
    size_t len = pk.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_public_key(key.get(), pk.data(), &len));

    // The output buffer must be large enough.
    bssl::ScopedEVP_MD_CTX md_ctx;
    ASSERT_TRUE(
        EVP_DigestSignInit(md_ctx.get(), nullptr, nullptr, nullptr, key.get()));
    std::vector<uint8_t> out(sig.size());
    size_t out_len = out.size() - 1;
    ERR_clear_error();
    EXPECT_FALSE(EVP_DigestSign(md_ctx.get(), out.data(), &out_len, msg.data(),
                                msg.size()));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_BUFFER_TOO_SMALL));

    // Signing and verifying are one-shot.
    EXPECT_FALSE(EVP_DigestSignUpdate(md_ctx.get(), msg.data(), msg.size()));
    EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_EVP,
                            EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE));
    out_len = out.size();
    EXPECT_FALSE(EVP_DigestSignFinal(md_ctx.get(), out.data(), &out_len));
    bssl::ScopedEVP_MD_CTX verify_ctx;
    ASSERT_TRUE(EVP_DigestVerifyInit(verify_ctx.get(), nullptr, nullptr,
                                     nullptr, key.get()));
    EXPECT_FALSE(
        EVP_DigestVerifyUpdate(verify_ctx.get(), msg.data(), msg.size()));
    EXPECT_FALSE(
        EVP_DigestVerifyFinal(verify_ctx.get(), sig.data(), sig.size()));
    ERR_clear_error();

    // A public key reports the signature size, but cannot sign.
    bssl::UniquePtr<EVP_PKEY> pub(
        EVP_PKEY_pqdsa_new_raw_public_key(key_nid, pk.data(), pk.size()));
    ASSERT_TRUE(pub);
    bssl::ScopedEVP_MD_CTX pub_ctx;
    ASSERT_TRUE(EVP_DigestSignInit(pub_ctx.get(), nullptr, nullptr, nullptr,
                                   pub.get()));
    out_len = 0;
    ASSERT_TRUE(EVP_DigestSign(pub_ctx.get(), nullptr, &out_len, msg.data(),
                               msg.size()));
    EXPECT_EQ(out_len, sig.size());
    EXPECT_FALSE(EVP_DigestSign(pub_ctx.get(), out.data(), &out_len, msg.data(),
                                msg.size()));
    // PQDSA reports a missing private key as |EVP_R_NO_KEY_SET|.
    EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_NO_KEY_SET));

    // Altered signatures fail with |EVP_R_INVALID_SIGNATURE|.
    std::vector<uint8_t> flipped = sig;
    flipped[sig.size() / 2] ^= 1;
    std::vector<uint8_t> extended = sig;
    extended.push_back(0);
    // PQDSA rejects an empty (NULL) signature with
    // |EVP_R_MISSING_PARAMETERS|, checked below.
    const std::vector<std::vector<uint8_t>> bad_sigs = {
        flipped,
        extended,
        std::vector<uint8_t>(sig.begin(), sig.end() - 1),
        std::vector<uint8_t>(sig.size(), 0),
    };
    for (const auto &bad : bad_sigs) {
      ERR_clear_error();
      bssl::ScopedEVP_MD_CTX bad_ctx;
      ASSERT_TRUE(EVP_DigestVerifyInit(bad_ctx.get(), nullptr, nullptr, nullptr,
                                       key.get()));
      EXPECT_FALSE(EVP_DigestVerify(bad_ctx.get(), bad.data(), bad.size(),
                                    msg.data(), msg.size()));
      EXPECT_TRUE(
          ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_SIGNATURE));
    }

    {
      ERR_clear_error();
      bssl::ScopedEVP_MD_CTX empty_ctx;
      ASSERT_TRUE(EVP_DigestVerifyInit(empty_ctx.get(), nullptr, nullptr,
                                       nullptr, key.get()));
      EXPECT_FALSE(EVP_DigestVerify(empty_ctx.get(), nullptr, 0, msg.data(),
                                    msg.size()));
      EXPECT_TRUE(
          ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_MISSING_PARAMETERS));
    }

    // Another key of the same NID, or of another parameter set, fails.
    bssl::UniquePtr<EVP_PKEY> other = GenerateKey(key_nid);
    ASSERT_TRUE(other);
    EXPECT_FALSE(DigestVerify(sig, other.get(), msg, {}));
    bssl::UniquePtr<EVP_PKEY> other_set =
        GenerateKey(key_nid == nid() ? NID_SLH_DSA_SHAKE_192s
                                     : NID_SLH_DSA_SHAKE_192s_WITH_SHAKE256);
    ASSERT_TRUE(other_set);
    EXPECT_FALSE(DigestVerify(sig, other_set.get(), msg, {}));
  }

  // An empty message can be signed.
  bssl::UniquePtr<EVP_PKEY> key = GenerateKey();
  ASSERT_TRUE(key);
  std::vector<uint8_t> sig;
  ASSERT_TRUE(DigestSign(&sig, key.get(), {}, {}));
  EXPECT_TRUE(DigestVerify(sig, key.get(), {}, {}));
  EXPECT_FALSE(DigestVerify(sig, key.get(), {0}, {}));
}

TEST_P(DISABLED_SLHDSAEVPSlowTest, KeyGenPaths) {
  for (int key_nid : {nid(), hash_nid()}) {
    SCOPED_TRACE(key_nid);
    bssl::UniquePtr<EVP_PKEY> key = GenerateKey(key_nid);
    ASSERT_TRUE(key);

    // A context with a key generates new keys with the key's NID.
    bssl::UniquePtr<EVP_PKEY_CTX> ctx(EVP_PKEY_CTX_new(key.get(), nullptr));
    ASSERT_TRUE(ctx);
    ASSERT_TRUE(EVP_PKEY_keygen_init(ctx.get()));
    EVP_PKEY *raw = nullptr;
    ASSERT_TRUE(EVP_PKEY_keygen(ctx.get(), &raw));
    bssl::UniquePtr<EVP_PKEY> from_template(raw);
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(from_template.get()), key_nid);
    EXPECT_EQ(EVP_PKEY_cmp(from_template.get(), key.get()), 0);

    // The NID may be set before |EVP_PKEY_keygen_init|.
    bssl::UniquePtr<EVP_PKEY_CTX> early(
        EVP_PKEY_CTX_new_id(EVP_PKEY_PQDSA, nullptr));
    ASSERT_TRUE(early);
    ASSERT_TRUE(EVP_PKEY_CTX_pqdsa_set_params(early.get(), key_nid));
    ASSERT_TRUE(EVP_PKEY_keygen_init(early.get()));
    raw = nullptr;
    ASSERT_TRUE(EVP_PKEY_keygen(early.get(), &raw));
    bssl::UniquePtr<EVP_PKEY> early_key(raw);
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(early_key.get()), key_nid);
  }
  ERR_clear_error();
  EXPECT_FALSE(EVP_PKEY_CTX_pqdsa_set_params(nullptr, nid()));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, ERR_R_PASSED_NULL_PARAMETER));

  // A key of type |EVP_PKEY_PQDSA| with no key material.
  bssl::UniquePtr<EVP_PKEY> empty(EVP_PKEY_new());
  ASSERT_TRUE(empty);
  ASSERT_TRUE(EVP_PKEY_set_type(empty.get(), EVP_PKEY_PQDSA));
  EXPECT_EQ(EVP_PKEY_size(empty.get()), 0);
  EXPECT_EQ(EVP_PKEY_bits(empty.get()), 0);
  size_t len;
  ERR_clear_error();
  EXPECT_FALSE(EVP_PKEY_get_raw_public_key(empty.get(), nullptr, &len));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_NO_PARAMETERS_SET));
  EXPECT_FALSE(EVP_PKEY_get_raw_private_key(empty.get(), nullptr, &len));
  EXPECT_EQ(EVP_PKEY_pqdsa_get_type(empty.get()), NID_undef);
  bssl::UniquePtr<EVP_PKEY> key = GenerateKey();
  ASSERT_TRUE(key);
  EXPECT_EQ(EVP_PKEY_cmp(empty.get(), key.get()), -2);
  std::vector<uint8_t> sig;
  EXPECT_FALSE(DigestSign(&sig, empty.get(), {1}, {}));
  ERR_clear_error();

  // Keys of other parameter sets, or of ML-DSA, differ.
  bssl::UniquePtr<EVP_PKEY> other_set =
      GenerateKey(nid() == NID_SLH_DSA_SHAKE_128s ? NID_SLH_DSA_SHAKE_192s
                                                  : NID_SLH_DSA_SHAKE_128s);
  ASSERT_TRUE(other_set);
  EXPECT_EQ(EVP_PKEY_cmp(key.get(), other_set.get()), 0);
  bssl::UniquePtr<EVP_PKEY_CTX> mldsa_ctx(
      EVP_PKEY_CTX_new_id(EVP_PKEY_PQDSA, nullptr));
  ASSERT_TRUE(mldsa_ctx);
  ASSERT_TRUE(EVP_PKEY_keygen_init(mldsa_ctx.get()));
  ASSERT_TRUE(EVP_PKEY_CTX_pqdsa_set_params(mldsa_ctx.get(), NID_MLDSA44));
  EVP_PKEY *raw = nullptr;
  ASSERT_TRUE(EVP_PKEY_keygen(mldsa_ctx.get(), &raw));
  bssl::UniquePtr<EVP_PKEY> mldsa(raw);
  // An ML-DSA key has the same key type, so the keys compare as
  // different keys (0) rather than different types (-1).
  EXPECT_EQ(EVP_PKEY_cmp(key.get(), mldsa.get()), 0);
  ERR_clear_error();
}

TEST_P(SLHDSAEVPTest, KeyCheck) {
  bssl::UniquePtr<EVP_PKEY> pkey = CachedKey();
  ASSERT_TRUE(pkey);
  bssl::UniquePtr<EVP_PKEY_CTX> ctx(EVP_PKEY_CTX_new(pkey.get(), nullptr));
  ASSERT_TRUE(ctx);
  EXPECT_TRUE(EVP_PKEY_check(ctx.get()));
  // As for ML-DSA, |EVP_PKEY_public_check| does not support PQDSA
  // keys.
  ERR_clear_error();
  EXPECT_FALSE(EVP_PKEY_public_check(ctx.get()));
  EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_EVP,
                          EVP_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE));

  // A public key has nothing to regenerate.
  std::vector<uint8_t> pk(GetParam().public_key_bytes);
  size_t len = pk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
  bssl::UniquePtr<EVP_PKEY> pub(
      EVP_PKEY_pqdsa_new_raw_public_key(nid(), pk.data(), pk.size()));
  ASSERT_TRUE(pub);
  bssl::UniquePtr<EVP_PKEY_CTX> pub_ctx(EVP_PKEY_CTX_new(pub.get(), nullptr));
  ASSERT_TRUE(pub_ctx);
  EXPECT_FALSE(EVP_PKEY_check(pub_ctx.get()));
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_MISSING_PRIVATE_KEY));
  EXPECT_FALSE(EVP_PKEY_public_check(pub_ctx.get()));
  ERR_clear_error();
}

// Marshal returns the encoding of |pkey| with |marshal|, or an empty vector on
// error.
std::vector<uint8_t> Marshal(EVP_PKEY *pkey,
                             int (*marshal)(CBB *, const EVP_PKEY *)) {
  bssl::ScopedCBB cbb;
  uint8_t *der;
  size_t der_len;
  if (!CBB_init(cbb.get(), 0) || !marshal(cbb.get(), pkey) ||
      !CBB_finish(cbb.get(), &der, &der_len)) {
    return {};
  }
  std::vector<uint8_t> ret(der, der + der_len);
  OPENSSL_free(der);
  return ret;
}

bssl::UniquePtr<EVP_PKEY> ParsePublicKey(const std::vector<uint8_t> &der) {
  CBS cbs;
  CBS_init(&cbs, der.data(), der.size());
  bssl::UniquePtr<EVP_PKEY> pkey(EVP_parse_public_key(&cbs));
  if (pkey == nullptr || CBS_len(&cbs) != 0) {
    return nullptr;
  }
  return pkey;
}

bssl::UniquePtr<EVP_PKEY> ParsePrivateKey(const std::vector<uint8_t> &der) {
  CBS cbs;
  CBS_init(&cbs, der.data(), der.size());
  bssl::UniquePtr<EVP_PKEY> pkey(EVP_parse_private_key(&cbs));
  if (pkey == nullptr || CBS_len(&cbs) != 0) {
    return nullptr;
  }
  return pkey;
}

// The DER encoding of the parameter set's OID, 2.16.840.1.101.3.4.3.x.
std::vector<uint8_t> OIDBytes(int nid) {
  uint8_t arc;
  switch (nid) {
    case NID_SLH_DSA_SHAKE_128s:
      arc = 26;
      break;
    case NID_SLH_DSA_SHAKE_192s:
      arc = 28;
      break;
    case NID_SLH_DSA_SHAKE_256s:
      arc = 30;
      break;
    case NID_SLH_DSA_SHAKE_128s_WITH_SHAKE128:
      arc = 41;
      break;
    case NID_SLH_DSA_SHAKE_192s_WITH_SHAKE256:
      arc = 43;
      break;
    case NID_SLH_DSA_SHAKE_256s_WITH_SHAKE256:
      arc = 45;
      break;
    default:
      abort();
  }
  return {0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, arc};
}

// RFC 9909, Sections 5 and 7.
TEST_P(SLHDSAEVPTest, ASN1) {
  // Both pure SLH-DSA and HashSLH-DSA keys.
  for (int key_nid : {nid(), hash_nid()}) {
    SCOPED_TRACE(OBJ_nid2sn(key_nid));
    bssl::UniquePtr<EVP_PKEY> pkey = CachedKey(key_nid);
    ASSERT_TRUE(pkey);
    std::vector<uint8_t> pk(GetParam().public_key_bytes);
    std::vector<uint8_t> sk(GetParam().private_key_bytes);
    size_t len = pk.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
    len = sk.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), sk.data(), &len));

    // SubjectPublicKeyInfo: the OID with no parameters, then the raw public
    // key.
    std::vector<uint8_t> spki = Marshal(pkey.get(), EVP_marshal_public_key);
    std::vector<uint8_t> expected = {0x30, static_cast<uint8_t>(16 + pk.size()),
                                     0x30, 0x0b};
    std::vector<uint8_t> oid = OIDBytes(key_nid);
    expected.insert(expected.end(), oid.begin(), oid.end());
    expected.insert(expected.end(),
                    {0x03, static_cast<uint8_t>(pk.size() + 1), 0x00});
    expected.insert(expected.end(), pk.begin(), pk.end());
    EXPECT_EQ(Bytes(spki), Bytes(expected));
    bssl::UniquePtr<EVP_PKEY> pub = ParsePublicKey(spki);
    ASSERT_TRUE(pub);
    EXPECT_EQ(EVP_PKEY_id(pub.get()), EVP_PKEY_PQDSA);
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pub.get()), key_nid);
    EXPECT_EQ(EVP_PKEY_cmp(pub.get(), pkey.get()), 1);

    // PKCS #8 v1: the raw private key, with no inner OCTET STRING.
    std::vector<uint8_t> pkcs8 = Marshal(pkey.get(), EVP_marshal_private_key);
    ASSERT_FALSE(pkcs8.empty());
    bssl::UniquePtr<EVP_PKEY> priv = ParsePrivateKey(pkcs8);
    ASSERT_TRUE(priv);
    std::vector<uint8_t> sk2(sk.size());
    len = sk2.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_private_key(priv.get(), sk2.data(), &len));
    EXPECT_EQ(Bytes(sk2), Bytes(sk));
    EXPECT_EQ(Bytes(pkcs8.data() + pkcs8.size() - sk.size(), sk.size()),
              Bytes(sk));
    EXPECT_EQ(Bytes(Marshal(priv.get(), EVP_marshal_public_key)), Bytes(spki));

    // Parsing does not regenerate PK.root, so a private key whose PK.root does
    // not match parses, but fails |EVP_PKEY_check|.
    std::vector<uint8_t> bad_pkcs8 = pkcs8;
    bad_pkcs8.back() ^= 1;
    bssl::UniquePtr<EVP_PKEY> bad_priv = ParsePrivateKey(bad_pkcs8);
    ASSERT_TRUE(bad_priv);
    bssl::UniquePtr<EVP_PKEY_CTX> check_ctx(
        EVP_PKEY_CTX_new(bad_priv.get(), nullptr));
    ASSERT_TRUE(check_ctx);
    ERR_clear_error();
    EXPECT_FALSE(EVP_PKEY_check(check_ctx.get()));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_PRIVATE_KEY));

    // Only PKCS #8 v1 is written, as for ML-DSA. The private key already
    // holds the public key. A v2 encoding parses; see |ASN1Errors|.
    ERR_clear_error();
    EXPECT_TRUE(Marshal(pkey.get(), EVP_marshal_private_key_v2).empty());
    EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_EVP,
                            EVP_R_UNSUPPORTED_ALGORITHM));

    // A public key has no private encoding.
    EXPECT_TRUE(Marshal(pub.get(), EVP_marshal_private_key).empty());

    // Wrong lengths. The SPKI's outer lengths are adjusted to match.
    std::vector<uint8_t> short_spki(spki.begin(), spki.end() - 1);
    short_spki[1]--;
    short_spki[3 + oid.size() + 2]--;
    EXPECT_FALSE(ParsePublicKey(short_spki));

    // Parameters MUST be absent (RFC 9909, Section 3). Insert a NULL.
    std::vector<uint8_t> with_params = spki;
    with_params[1] += 2;
    with_params[3] += 2;
    with_params.insert(with_params.begin() + 4 + oid.size(), {0x05, 0x00});
    EXPECT_FALSE(ParsePublicKey(with_params));

    // Unsupported parameter sets, such as SLH-DSA-SHAKE-128f (sigAlgs 27) and
    // HashSLH-DSA-SHAKE-128f with SHAKE128 (sigAlgs 42).
    std::vector<uint8_t> other_oid = spki;
    for (uint8_t arc : {27, 42}) {
      other_oid[4 + oid.size() - 1] = arc;
      EXPECT_FALSE(ParsePublicKey(other_oid));
    }
    ERR_clear_error();
  }
}

TEST_P(SLHDSAEVPTest, Print) {
  bssl::UniquePtr<EVP_PKEY> pkey = CachedKey();
  ASSERT_TRUE(pkey);
  bssl::UniquePtr<BIO> bio(BIO_new(BIO_s_mem()));
  ASSERT_TRUE(bio);
  ASSERT_TRUE(EVP_PKEY_print_public(bio.get(), pkey.get(), 0, nullptr));
  ASSERT_TRUE(EVP_PKEY_print_private(bio.get(), pkey.get(), 0, nullptr));
  const uint8_t *contents;
  size_t len;
  ASSERT_TRUE(BIO_mem_contents(bio.get(), &contents, &len));
  const std::string out(reinterpret_cast<const char *>(contents), len);
  EXPECT_NE(out.find("Public-Key: (" +
                     std::to_string(8 * GetParam().public_key_bytes) + " bit)"),
            std::string::npos);
  EXPECT_NE(
      out.find("Private-Key: (" +
               std::to_string(8 * GetParam().private_key_bytes) + " bit)"),
      std::string::npos);
}

// Keys and signatures generated by OpenSSL 3.5.
TEST_P(SLHDSAEVPTest, OpenSSLInterop) {
  FileTestGTest(
      "crypto/evp_extra/slhdsa_ossl_interop_tests.txt", [&](FileTest *t) {
        std::string algorithm;
        std::vector<uint8_t> spki, pkcs8, msg, sig, ctx_str, sig_ctx, cert_der;
        ASSERT_TRUE(t->GetAttribute(&algorithm, "algorithm"));
        ASSERT_TRUE(t->GetBytes(&spki, "spki"));
        ASSERT_TRUE(t->GetBytes(&pkcs8, "pkcs8"));
        ASSERT_TRUE(t->GetBytes(&msg, "msg"));
        ASSERT_TRUE(t->GetBytes(&sig, "sig"));
        ASSERT_TRUE(t->GetBytes(&ctx_str, "ctx"));
        ASSERT_TRUE(t->GetBytes(&sig_ctx, "sig_ctx"));
        ASSERT_TRUE(t->GetBytes(&cert_der, "cert"));
        if (OBJ_txt2nid(algorithm.c_str()) != nid()) {
          return;
        }

        bssl::UniquePtr<EVP_PKEY> pub = ParsePublicKey(spki);
        ASSERT_TRUE(pub);
        bssl::UniquePtr<EVP_PKEY> priv = ParsePrivateKey(pkcs8);
        ASSERT_TRUE(priv);
        EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pub.get()), nid());
        EXPECT_EQ(EVP_PKEY_cmp(pub.get(), priv.get()), 1);

        // AWS-LC's encodings match OpenSSL's byte for byte.
        EXPECT_EQ(Bytes(Marshal(pub.get(), EVP_marshal_public_key)),
                  Bytes(spki));
        EXPECT_EQ(Bytes(Marshal(priv.get(), EVP_marshal_private_key)),
                  Bytes(pkcs8));

        EXPECT_TRUE(DigestVerify(sig, pub.get(), msg, {}));
        EXPECT_TRUE(DigestVerify(sig_ctx, pub.get(), msg, ctx_str));
        EXPECT_FALSE(DigestVerify(sig_ctx, pub.get(), msg, {}));

        // A self-signed certificate made by OpenSSL parses, verifies,
        // uses the parameter set's OID, and re-encodes byte for
        // byte.
        const uint8_t *p = cert_der.data();
        bssl::UniquePtr<X509> cert(d2i_X509(nullptr, &p, cert_der.size()));
        ASSERT_TRUE(cert);
        EXPECT_EQ(p, cert_der.data() + cert_der.size());
        EXPECT_EQ(X509_get_signature_nid(cert.get()), nid());
        EXPECT_EQ(X509_verify(cert.get(), X509_get0_pubkey(cert.get())), 1);
        // It is signed with the vectors' key.
        EXPECT_EQ(EVP_PKEY_cmp(X509_get0_pubkey(cert.get()), pub.get()), 1);
        uint8_t *der = nullptr;
        const int der_len = i2d_X509(cert.get(), &der);
        ASSERT_GT(der_len, 0);
        bssl::UniquePtr<uint8_t> der_owner(der);
        EXPECT_EQ(Bytes(der, der_len), Bytes(cert_der));
      });
}

// RFC 9909, Section 4: X.509 signatures.
TEST_P(DISABLED_SLHDSAEVPSlowTest, X509) {
  // Both pure SLH-DSA and HashSLH-DSA keys.
  for (int key_nid : {nid(), hash_nid()}) {
    SCOPED_TRACE(OBJ_nid2sn(key_nid));
    bssl::UniquePtr<EVP_PKEY> pkey = GenerateKey(key_nid);
    ASSERT_TRUE(pkey);
    bssl::UniquePtr<X509> cert(X509_new());
    ASSERT_TRUE(cert);
    bssl::UniquePtr<X509_NAME> name(X509_NAME_new());
    ASSERT_TRUE(name);
    ASSERT_TRUE(X509_NAME_add_entry_by_txt(
        name.get(), "CN", MBSTRING_ASC,
        reinterpret_cast<const uint8_t *>("SLH-DSA"), -1, -1, 0));
    ASSERT_TRUE(X509_set_version(cert.get(), X509_VERSION_3));
    ASSERT_TRUE(X509_set_subject_name(cert.get(), name.get()));
    ASSERT_TRUE(X509_set_issuer_name(cert.get(), name.get()));
    ASSERT_TRUE(X509_set_pubkey(cert.get(), pkey.get()));
    ASSERT_TRUE(ASN1_TIME_set(X509_getm_notBefore(cert.get()), 0));
    ASSERT_TRUE(ASN1_TIME_set(X509_getm_notAfter(cert.get()), 1000));
    ASSERT_TRUE(X509_sign(cert.get(), pkey.get(), nullptr));

    // The signature algorithm is the key's OID, with no parameters.
    const X509_ALGOR *sigalg = X509_get0_tbs_sigalg(cert.get());
    const ASN1_OBJECT *obj;
    int param_type;
    X509_ALGOR_get0(&obj, &param_type, nullptr, sigalg);
    EXPECT_EQ(OBJ_obj2nid(obj), key_nid);
    EXPECT_EQ(param_type, V_ASN1_UNDEF);
    EXPECT_EQ(X509_verify(cert.get(), pkey.get()), 1);

    // The certificate survives a round trip and still verifies.
    uint8_t *der = nullptr;
    const int der_len = i2d_X509(cert.get(), &der);
    ASSERT_GT(der_len, 0);
    bssl::UniquePtr<uint8_t> der_owner(der);
    const uint8_t *p = der;
    bssl::UniquePtr<X509> parsed(d2i_X509(nullptr, &p, der_len));
    ASSERT_TRUE(parsed);
    bssl::UniquePtr<EVP_PKEY> cert_key(X509_get_pubkey(parsed.get()));
    ASSERT_TRUE(cert_key);
    EXPECT_EQ(X509_verify(parsed.get(), cert_key.get()), 1);

    // Another key fails, whether of the same or a different parameter set.
    bssl::UniquePtr<EVP_PKEY> other = GenerateKey(key_nid);
    ASSERT_TRUE(other);
    EXPECT_NE(X509_verify(parsed.get(), other.get()), 1);
    const int other_nid = nid() == NID_SLH_DSA_SHAKE_128s
                              ? NID_SLH_DSA_SHAKE_192s
                              : NID_SLH_DSA_SHAKE_128s;
    bssl::UniquePtr<EVP_PKEY_CTX> ctx(
        EVP_PKEY_CTX_new_id(EVP_PKEY_PQDSA, nullptr));
    EVP_PKEY *mismatched = nullptr;
    ASSERT_TRUE(EVP_PKEY_keygen_init(ctx.get()));
    ASSERT_TRUE(EVP_PKEY_CTX_pqdsa_set_params(ctx.get(), other_nid));
    ASSERT_TRUE(EVP_PKEY_keygen(ctx.get(), &mismatched));
    bssl::UniquePtr<EVP_PKEY> mismatched_owner(mismatched);
    EXPECT_NE(X509_verify(parsed.get(), mismatched), 1);

    // The same key as the other of SLH-DSA and HashSLH-DSA also fails.
    std::vector<uint8_t> pk(GetParam().public_key_bytes);
    size_t len = pk.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
    bssl::UniquePtr<EVP_PKEY> other_mode(EVP_PKEY_pqdsa_new_raw_public_key(
        key_nid == nid() ? hash_nid() : nid(), pk.data(), pk.size()));
    ASSERT_TRUE(other_mode);
    EXPECT_NE(X509_verify(parsed.get(), other_mode.get()), 1);
    ERR_clear_error();
  }
}

// The DER encoding of an ASN.1 NULL, for AlgorithmIdentifier parameters.
const uint8_t kASN1Null[] = {0x05, 0x00};

// BuildSPKI returns a SubjectPublicKeyInfo with the given fields.
std::vector<uint8_t> BuildSPKI(const std::vector<uint8_t> &oid_der,
                               bool null_params, uint8_t unused_bits,
                               const std::vector<uint8_t> &key) {
  bssl::ScopedCBB cbb;
  CBB spki, alg, bits;
  uint8_t *der;
  size_t der_len;
  if (!CBB_init(cbb.get(), 0) ||
      !CBB_add_asn1(cbb.get(), &spki, CBS_ASN1_SEQUENCE) ||
      !CBB_add_asn1(&spki, &alg, CBS_ASN1_SEQUENCE) ||
      !CBB_add_bytes(&alg, oid_der.data(), oid_der.size()) ||
      (null_params && !CBB_add_bytes(&alg, kASN1Null, sizeof(kASN1Null))) ||
      !CBB_add_asn1(&spki, &bits, CBS_ASN1_BITSTRING) ||
      !CBB_add_u8(&bits, unused_bits) ||
      !CBB_add_bytes(&bits, key.data(), key.size()) ||
      !CBB_finish(cbb.get(), &der, &der_len)) {
    return {};
  }
  bssl::UniquePtr<uint8_t> owner(der);
  return std::vector<uint8_t>(der, der + der_len);
}

// BuildPKCS8 returns a PKCS #8 PrivateKeyInfo with the given fields, version 1
// if |public_key| is NULL and version 2 otherwise. |public_key| is the
// contents of the [1] BIT STRING, including the unused-bits byte.
std::vector<uint8_t> BuildPKCS8(const std::vector<uint8_t> &oid_der,
                                bool null_params,
                                const std::vector<uint8_t> &private_key,
                                const std::vector<uint8_t> *public_key) {
  bssl::ScopedCBB cbb;
  CBB pkcs8, alg, priv, pub;
  uint8_t *der;
  size_t der_len;
  if (!CBB_init(cbb.get(), 0) ||
      !CBB_add_asn1(cbb.get(), &pkcs8, CBS_ASN1_SEQUENCE) ||
      !CBB_add_asn1_uint64(&pkcs8, public_key == nullptr ? 0 : 1) ||
      !CBB_add_asn1(&pkcs8, &alg, CBS_ASN1_SEQUENCE) ||
      !CBB_add_bytes(&alg, oid_der.data(), oid_der.size()) ||
      (null_params && !CBB_add_bytes(&alg, kASN1Null, sizeof(kASN1Null))) ||
      !CBB_add_asn1(&pkcs8, &priv, CBS_ASN1_OCTETSTRING) ||
      !CBB_add_bytes(&priv, private_key.data(), private_key.size()) ||
      (public_key != nullptr &&
       (!CBB_add_asn1(&pkcs8, &pub, CBS_ASN1_CONTEXT_SPECIFIC | 1) ||
        !CBB_add_bytes(&pub, public_key->data(), public_key->size()))) ||
      !CBB_finish(cbb.get(), &der, &der_len)) {
    return {};
  }
  bssl::UniquePtr<uint8_t> owner(der);
  return std::vector<uint8_t>(der, der + der_len);
}

// Malformed and unsupported encodings fail to parse (RFC 9909, Sections 3, 5
// and 7), for both kinds of key.
TEST_P(SLHDSAEVPTest, ASN1Errors) {
  for (int key_nid : {nid(), hash_nid()}) {
    SCOPED_TRACE(OBJ_nid2sn(key_nid));
    bssl::UniquePtr<EVP_PKEY> pkey = CachedKey(key_nid);
    ASSERT_TRUE(pkey);
    std::vector<uint8_t> pk(GetParam().public_key_bytes);
    std::vector<uint8_t> sk(GetParam().private_key_bytes);
    size_t len = pk.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
    len = sk.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), sk.data(), &len));
    const std::vector<uint8_t> oid = OIDBytes(key_nid);

    // The builders produce the canonical encodings.
    ASSERT_EQ(Bytes(BuildSPKI(oid, false, 0, pk)),
              Bytes(Marshal(pkey.get(), EVP_marshal_public_key)));
    ASSERT_EQ(Bytes(BuildPKCS8(oid, false, sk, nullptr)),
              Bytes(Marshal(pkey.get(), EVP_marshal_private_key)));

    // PKCS #8 v2, with the matching public key, parses to the same key.
    // The [1] BIT STRING's contents: no unused bits, then the public key.
    std::vector<uint8_t> v2_pub(1 + pk.size(), 0x00);
    std::copy(pk.begin(), pk.end(), v2_pub.begin() + 1);
    bssl::UniquePtr<EVP_PKEY> priv_v2 =
        ParsePrivateKey(BuildPKCS8(oid, false, sk, &v2_pub));
    ASSERT_TRUE(priv_v2);
    EXPECT_EQ(EVP_PKEY_cmp(priv_v2.get(), pkey.get()), 1);

    // SubjectPublicKeyInfo: parameters, unused bits, and wrong lengths.
    std::vector<uint8_t> pk_long = pk, pk_short(pk.begin(), pk.end() - 1);
    pk_long.push_back(0);
    for (const auto &bad :
         {BuildSPKI(oid, true, 0, pk), BuildSPKI(oid, false, 1, pk),
          BuildSPKI(oid, false, 0, pk_long),
          BuildSPKI(oid, false, 0, pk_short)}) {
      EXPECT_FALSE(ParsePublicKey(bad));
    }

    // PKCS #8: parameters, wrong lengths, and an inner OCTET STRING, which
    // RFC 9909 does not use.
    std::vector<uint8_t> sk_long = sk, sk_short(sk.begin(), sk.end() - 1);
    sk_long.push_back(0);
    std::vector<uint8_t> wrapped(2 + sk.size());
    wrapped[0] = CBS_ASN1_OCTETSTRING;
    wrapped[1] = static_cast<uint8_t>(sk.size());
    std::copy(sk.begin(), sk.end(), wrapped.begin() + 2);
    for (const auto &bad : {BuildPKCS8(oid, true, sk, nullptr),
                            BuildPKCS8(oid, false, sk_long, nullptr),
                            BuildPKCS8(oid, false, sk_short, nullptr),
                            BuildPKCS8(oid, false, wrapped, nullptr)}) {
      EXPECT_FALSE(ParsePrivateKey(bad));
    }

    // PKCS #8 v2: a malformed public key is a decoding error, and a different
    // one is an invalid private key.
    std::vector<uint8_t> bad_padding = v2_pub;
    bad_padding[0] = 1;
    std::vector<uint8_t> truncated(v2_pub.begin(), v2_pub.end() - 1);
    std::vector<uint8_t> padding_only = {0x00};
    for (const auto *bad_pub : {&bad_padding, &truncated, &padding_only}) {
      ERR_clear_error();
      EXPECT_FALSE(ParsePrivateKey(BuildPKCS8(oid, false, sk, bad_pub)));
      EXPECT_TRUE(
          ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_DECODE_ERROR));
    }
    std::vector<uint8_t> other_pub = v2_pub;
    other_pub.back() ^= 1;
    ERR_clear_error();
    EXPECT_FALSE(ParsePrivateKey(BuildPKCS8(oid, false, sk, &other_pub)));
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_EVP, EVP_R_INVALID_PRIVATE_KEY));
  }

  // OIDs of the NIST SLH-DSA and HashSLH-DSA algorithms that AWS-LC does not
  // implement: the "f" sets (27, 29, 31, 42, 44, 46) and the SHA-2 HashSLH-DSA
  // sets (35-40).
  bssl::UniquePtr<EVP_PKEY> pkey = CachedKey();
  ASSERT_TRUE(pkey);
  std::vector<uint8_t> pk(GetParam().public_key_bytes);
  size_t len = pk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
  for (uint8_t arc : {27, 29, 31, 35, 36, 37, 38, 39, 40, 42, 44, 46}) {
    SCOPED_TRACE(static_cast<int>(arc));
    std::vector<uint8_t> oid = OIDBytes(nid());
    oid.back() = arc;
    EXPECT_FALSE(ParsePublicKey(BuildSPKI(oid, false, 0, pk)));
  }
  ERR_clear_error();
}

// The generic DER and PEM functions handle SLH-DSA keys, and keep their NIDs.
TEST_P(SLHDSAEVPTest, DERAndPEM) {
  for (int key_nid : {nid(), hash_nid()}) {
    SCOPED_TRACE(OBJ_nid2sn(key_nid));
    bssl::UniquePtr<EVP_PKEY> pkey = CachedKey(key_nid);
    ASSERT_TRUE(pkey);
    const std::vector<uint8_t> pkcs8 =
        Marshal(pkey.get(), EVP_marshal_private_key);
    const std::vector<uint8_t> spki =
        Marshal(pkey.get(), EVP_marshal_public_key);

    // d2i_PrivateKey, d2i_AutoPrivateKey and i2d_PrivateKey use PKCS #8.
    const uint8_t *p = pkcs8.data();
    bssl::UniquePtr<EVP_PKEY> priv(
        d2i_PrivateKey(EVP_PKEY_PQDSA, nullptr, &p, pkcs8.size()));
    ASSERT_TRUE(priv);
    EXPECT_EQ(p, pkcs8.data() + pkcs8.size());
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(priv.get()), key_nid);
    p = pkcs8.data();
    bssl::UniquePtr<EVP_PKEY> auto_priv(
        d2i_AutoPrivateKey(nullptr, &p, pkcs8.size()));
    ASSERT_TRUE(auto_priv);
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(auto_priv.get()), key_nid);
    uint8_t *der = nullptr;
    int der_len = i2d_PrivateKey(priv.get(), &der);
    ASSERT_GT(der_len, 0);
    bssl::UniquePtr<uint8_t> der_owner(der);
    EXPECT_EQ(Bytes(der, der_len), Bytes(pkcs8));
    // The key type is |EVP_PKEY_PQDSA|, so another type fails.
    p = pkcs8.data();
    ERR_clear_error();
    EXPECT_FALSE(bssl::UniquePtr<EVP_PKEY>(
        d2i_PrivateKey(EVP_PKEY_ED25519, nullptr, &p, pkcs8.size())));
    ERR_clear_error();

    // d2i_PUBKEY and i2d_PUBKEY use SubjectPublicKeyInfo.
    p = spki.data();
    bssl::UniquePtr<EVP_PKEY> pub(d2i_PUBKEY(nullptr, &p, spki.size()));
    ASSERT_TRUE(pub);
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pub.get()), key_nid);
    der = nullptr;
    der_len = i2d_PUBKEY(pub.get(), &der);
    ASSERT_GT(der_len, 0);
    bssl::UniquePtr<uint8_t> pub_owner(der);
    EXPECT_EQ(Bytes(der, der_len), Bytes(spki));

    // EVP_PKEY2PKCS8 and EVP_PKCS82PKEY.
    bssl::UniquePtr<PKCS8_PRIV_KEY_INFO> p8(EVP_PKEY2PKCS8(pkey.get()));
    ASSERT_TRUE(p8);
    bssl::UniquePtr<EVP_PKEY> from_p8(EVP_PKCS82PKEY(p8.get()));
    ASSERT_TRUE(from_p8);
    EXPECT_EQ(EVP_PKEY_cmp(from_p8.get(), pkey.get()), 1);
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(from_p8.get()), key_nid);

    // PEM, for private and public keys.
    bssl::UniquePtr<BIO> bio(BIO_new(BIO_s_mem()));
    ASSERT_TRUE(bio);
    ASSERT_TRUE(PEM_write_bio_PrivateKey(bio.get(), pkey.get(), nullptr,
                                         nullptr, 0, nullptr, nullptr));
    ASSERT_TRUE(PEM_write_bio_PUBKEY(bio.get(), pkey.get()));
    bssl::UniquePtr<EVP_PKEY> pem_priv(
        PEM_read_bio_PrivateKey(bio.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(pem_priv);
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pem_priv.get()), key_nid);
    EXPECT_EQ(EVP_PKEY_cmp(pem_priv.get(), pkey.get()), 1);
    bssl::UniquePtr<EVP_PKEY> pem_pub(
        PEM_read_bio_PUBKEY(bio.get(), nullptr, nullptr, nullptr));
    ASSERT_TRUE(pem_pub);
    EXPECT_EQ(EVP_PKEY_pqdsa_get_type(pem_pub.get()), key_nid);
    EXPECT_EQ(EVP_PKEY_cmp(pem_pub.get(), pkey.get()), 1);
  }
}

// MakeCert returns a self-signed certificate for |key|, signed with |md|, or
// nullptr if signing fails.
bssl::UniquePtr<X509> MakeCert(EVP_PKEY *key, const EVP_MD *md) {
  bssl::UniquePtr<X509> cert(X509_new());
  bssl::UniquePtr<X509_NAME> name(X509_NAME_new());
  if (!cert || !name ||
      !X509_NAME_add_entry_by_txt(name.get(), "CN", MBSTRING_ASC,
                                  reinterpret_cast<const uint8_t *>("SLH-DSA"),
                                  -1, -1, 0) ||
      !X509_set_version(cert.get(), X509_VERSION_3) ||
      !X509_set_subject_name(cert.get(), name.get()) ||
      !X509_set_issuer_name(cert.get(), name.get()) ||
      !X509_set_pubkey(cert.get(), key) ||
      !ASN1_TIME_set(X509_getm_notBefore(cert.get()), 0) ||
      !ASN1_TIME_set(X509_getm_notAfter(cert.get()), 1000) ||
      !X509_sign(cert.get(), key, md)) {
    return nullptr;
  }
  return cert;
}

TEST_P(DISABLED_SLHDSAEVPSlowTest, X509Errors) {
  if (!Is128s()) {
    GTEST_SKIP() << "Signing is slow; SLH-DSA-SHAKE-128s covers this";
  }
  for (int key_nid : {nid(), hash_nid()}) {
    SCOPED_TRACE(OBJ_nid2sn(key_nid));
    bssl::UniquePtr<EVP_PKEY> key = GenerateKey(key_nid);
    ASSERT_TRUE(key);

    // Signing takes no digest, or a HashSLH-DSA key's own pre-hash function.
    EXPECT_FALSE(MakeCert(key.get(), EVP_sha256()));
    ERR_clear_error();
    bssl::UniquePtr<X509> cert =
        MakeCert(key.get(), key_nid == nid() ? nullptr : HashMD());
    ASSERT_TRUE(cert);
    EXPECT_EQ(X509_verify(cert.get(), key.get()), 1);

    // The other kind of key with the same bytes, and keys of other parameter
    // sets or algorithms, have the wrong type.
    std::vector<uint8_t> pk(GetParam().public_key_bytes);
    size_t len = pk.size();
    ASSERT_TRUE(EVP_PKEY_get_raw_public_key(key.get(), pk.data(), &len));
    bssl::UniquePtr<EVP_PKEY> other_mode(EVP_PKEY_pqdsa_new_raw_public_key(
        key_nid == nid() ? hash_nid() : nid(), pk.data(), pk.size()));
    ASSERT_TRUE(other_mode);
    bssl::UniquePtr<EVP_PKEY_CTX> mldsa_ctx(
        EVP_PKEY_CTX_new_id(EVP_PKEY_PQDSA, nullptr));
    ASSERT_TRUE(mldsa_ctx);
    ASSERT_TRUE(EVP_PKEY_keygen_init(mldsa_ctx.get()));
    ASSERT_TRUE(EVP_PKEY_CTX_pqdsa_set_params(mldsa_ctx.get(), NID_MLDSA44));
    EVP_PKEY *raw = nullptr;
    ASSERT_TRUE(EVP_PKEY_keygen(mldsa_ctx.get(), &raw));
    bssl::UniquePtr<EVP_PKEY> mldsa(raw);
    for (EVP_PKEY *wrong : {other_mode.get(), mldsa.get()}) {
      ERR_clear_error();
      EXPECT_NE(X509_verify(cert.get(), wrong), 1);
      EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_ASN1,
                              ASN1_R_WRONG_PUBLIC_KEY_TYPE));
    }

    // RFC 9909, Section 3: the parameters MUST be absent. The test edits the
    // parsed algorithm identifiers directly, which keeps the signed encoding.
    X509_ALGOR *tbs_alg =
        const_cast<X509_ALGOR *>(X509_get0_tbs_sigalg(cert.get()));
    const X509_ALGOR *outer_const;
    X509_get0_signature(nullptr, &outer_const, cert.get());
    X509_ALGOR *outer = const_cast<X509_ALGOR *>(outer_const);
    ASSERT_TRUE(
        X509_ALGOR_set0(outer, OBJ_nid2obj(key_nid), V_ASN1_NULL, nullptr));
    ERR_clear_error();
    EXPECT_NE(X509_verify(cert.get(), key.get()), 1);
    EXPECT_TRUE(ErrorEquals(ERR_get_error(), ERR_LIB_X509,
                            X509_R_SIGNATURE_ALGORITHM_MISMATCH));
    ASSERT_TRUE(
        X509_ALGOR_set0(tbs_alg, OBJ_nid2obj(key_nid), V_ASN1_NULL, nullptr));
    ERR_clear_error();
    EXPECT_NE(X509_verify(cert.get(), key.get()), 1);
    EXPECT_TRUE(
        ErrorEquals(ERR_get_error(), ERR_LIB_X509, X509_R_INVALID_PARAMETER));
  }

  // A certificate request.
  bssl::UniquePtr<EVP_PKEY> key = GenerateKey();
  ASSERT_TRUE(key);
  bssl::UniquePtr<X509_REQ> req(X509_REQ_new());
  ASSERT_TRUE(req);
  ASSERT_TRUE(X509_REQ_set_pubkey(req.get(), key.get()));
  ASSERT_TRUE(X509_REQ_sign(req.get(), key.get(), nullptr));
  EXPECT_EQ(X509_REQ_verify(req.get(), key.get()), 1);
  EXPECT_EQ(X509_REQ_get_signature_nid(req.get()), nid());
  EXPECT_TRUE(X509_REQ_check_private_key(req.get(), key.get()));
  ERR_clear_error();
}

TEST_P(SLHDSAEVPTest, PrintErrors) {
  bssl::UniquePtr<EVP_PKEY> pkey = CachedKey(hash_nid());
  ASSERT_TRUE(pkey);

  // HashSLH-DSA keys print, and so do their parameters, of which there are
  // none.
  bssl::UniquePtr<BIO> mem(BIO_new(BIO_s_mem()));
  ASSERT_TRUE(mem);
  ASSERT_TRUE(EVP_PKEY_print_private(mem.get(), pkey.get(), 0, nullptr));
  EVP_PKEY_print_params(mem.get(), pkey.get(), 0, nullptr);
  const uint8_t *data = nullptr;
  size_t len = 0;
  ASSERT_TRUE(BIO_mem_contents(mem.get(), &data, &len));
  const uint8_t *newline =
      static_cast<const uint8_t *>(OPENSSL_memchr(data, '\n', len));
  ASSERT_TRUE(newline);
  size_t budget = static_cast<size_t>(newline - data) + 1;

  // A public key has no private key to print.
  std::vector<uint8_t> pk(GetParam().public_key_bytes);
  len = pk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_public_key(pkey.get(), pk.data(), &len));
  bssl::UniquePtr<EVP_PKEY> pub(
      EVP_PKEY_pqdsa_new_raw_public_key(hash_nid(), pk.data(), pk.size()));
  ASSERT_TRUE(pub);
  ERR_clear_error();
  EXPECT_FALSE(EVP_PKEY_print_private(mem.get(), pub.get(), 0, nullptr));
  // The PQDSA printer reports |ERR_R_PASSED_NULL_PARAMETER|.
  EXPECT_TRUE(
      ErrorEquals(ERR_get_error(), ERR_LIB_EVP, ERR_R_PASSED_NULL_PARAMETER));

  // A failure to write the hex dump is reported. The BIO accepts |budget|
  // bytes, the header, and then fails every write.
  bssl::UniquePtr<BIO_METHOD> method(BIO_meth_new(0, nullptr));
  ASSERT_TRUE(method);
  ASSERT_TRUE(BIO_meth_set_create(method.get(), [](BIO *b) -> int {
    BIO_set_init(b, 1);
    return 1;
  }));
  ASSERT_TRUE(BIO_meth_set_write(
      method.get(), [](BIO *b, const char *in, int len_arg) -> int {
        size_t *remaining = static_cast<size_t *>(BIO_get_data(b));
        if (len_arg < 0 || static_cast<size_t>(len_arg) > *remaining) {
          return -1;
        }
        *remaining -= static_cast<size_t>(len_arg);
        return len_arg;
      }));
  bssl::UniquePtr<BIO> bio(BIO_new(method.get()));
  ASSERT_TRUE(bio);
  BIO_set_data(bio.get(), &budget);
  EXPECT_FALSE(EVP_PKEY_print_private(bio.get(), pkey.get(), 0, nullptr));
  EXPECT_EQ(budget, 0u);
  ERR_clear_error();
}

#if defined(AWSLC_FIPS)
// SLH-DSA is not yet an approved service, including through EVP.
TEST_P(DISABLED_SLHDSAEVPSlowTest, NotApproved) {
  if (!Is128s()) {
    GTEST_SKIP() << "Signing is slow; SLH-DSA-SHAKE-128s covers this";
  }
  FIPSStatus approved = AWSLC_APPROVED;
  bssl::UniquePtr<EVP_PKEY> pkey;
  CALL_SERVICE_AND_CHECK_APPROVED(approved, pkey = GenerateKey());
  ASSERT_TRUE(pkey);
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);

  const std::vector<uint8_t> msg = {1, 2, 3};
  std::vector<uint8_t> sig;
  CALL_SERVICE_AND_CHECK_APPROVED(
      approved, ASSERT_TRUE(DigestSign(&sig, pkey.get(), msg, {})));
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);
  CALL_SERVICE_AND_CHECK_APPROVED(
      approved, ASSERT_TRUE(DigestVerify(sig, pkey.get(), msg, {})));
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);

  bssl::UniquePtr<EVP_PKEY> hash_key;
  CALL_SERVICE_AND_CHECK_APPROVED(approved, hash_key = GenerateKey(hash_nid()));
  ASSERT_TRUE(hash_key);
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);
  CALL_SERVICE_AND_CHECK_APPROVED(
      approved, ASSERT_TRUE(DigestSign(&sig, hash_key.get(), msg, {})));
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);
  const std::vector<uint8_t> digest = Prehash(HashMD(), msg);
  CALL_SERVICE_AND_CHECK_APPROVED(
      approved, ASSERT_TRUE(PrehashSign(&sig, hash_key.get(), digest, {})));
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);
  CALL_SERVICE_AND_CHECK_APPROVED(
      approved, ASSERT_TRUE(PrehashVerify(sig, hash_key.get(), digest, {})));
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);

  std::vector<uint8_t> sk(GetParam().private_key_bytes);
  size_t len = sk.size();
  ASSERT_TRUE(EVP_PKEY_get_raw_private_key(pkey.get(), sk.data(), &len));
  bssl::UniquePtr<EVP_PKEY> imported;
  CALL_SERVICE_AND_CHECK_APPROVED(
      approved, imported.reset(EVP_PKEY_pqdsa_new_raw_private_key(
                    nid(), sk.data(), sk.size())));
  ASSERT_TRUE(imported);
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);
  bssl::UniquePtr<EVP_PKEY_CTX> check_ctx(
      EVP_PKEY_CTX_new(imported.get(), nullptr));
  ASSERT_TRUE(check_ctx);
  CALL_SERVICE_AND_CHECK_APPROVED(approved,
                                  ASSERT_TRUE(EVP_PKEY_check(check_ctx.get())));
  EXPECT_EQ(approved, AWSLC_NOT_APPROVED);
}
#endif

}  // namespace
