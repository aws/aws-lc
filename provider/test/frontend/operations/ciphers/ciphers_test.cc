// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// Properties of the generic cipher slots, which every row without its own
// table shares. Each is driven through a representative row.

#include "test/frontend/operations/ciphers/ciphers_test.h"

#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/params.h>

#include <set>
#include <string>
#include <vector>

#include "boundary.h"

namespace awslc_provider_test {
namespace {

// NIST SP 800-38A F.2.1, CBC-AES128.Encrypt.
constexpr char kKey[] = "2b7e151628aed2a6abf7158809cf4f3c";
constexpr char kIv[] = "000102030405060708090a0b0c0d0e0f";
constexpr char kPlaintext[] =
    "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51";
constexpr char kCiphertext[] =
    "7649abac8119b246cee98e9b12e9197d5086cb9b507219ee95db113a917678b2";

// How the provider tags AWS-LC's reasons.
constexpr int kAwslcLibCipher = 30;
constexpr int kAwslcCipherBadDecrypt = 101;

class CipherTest : public ProviderTest {
 protected:
  void SetUp() override {
    ProviderTest::SetUp();
    key_ = FromHex(kKey);
    iv_ = FromHex(kIv);
    plaintext_ = FromHex(kPlaintext);
    ciphertext_ = FromHex(kCiphertext);
  }

  CipherPtr Fetch(const char *propq, const char *name = "AES-128-CBC") {
    return CipherPtr(EVP_CIPHER_fetch(libctx(), name, propq));
  }

  // The context after one block and one byte of |plaintext_|.
  CipherCtxPtr EncryptPartially(EVP_CIPHER *cipher, const Bytes &iv) {
    CipherCtxPtr ctx(EVP_CIPHER_CTX_new());
    unsigned char out[64];
    int len = 0;
    if (!ctx ||
        !EVP_EncryptInit_ex2(ctx.get(), cipher, key_.data(), DataOrNull(iv),
                             nullptr) ||
        !EVP_EncryptUpdate(ctx.get(), out, &len, plaintext_.data(), 17)) {
      return nullptr;
    }
    return ctx;
  }

  Bytes key_, iv_, plaintext_, ciphertext_;
};

TEST_F(CipherTest, DeclaresParams) {
  CipherPtr cipher = Fetch(kRequireAwslc);
  ASSERT_TRUE(cipher);
  EXPECT_EQ((std::set<std::string>{
                OSSL_CIPHER_PARAM_KEYLEN, OSSL_CIPHER_PARAM_IVLEN,
                OSSL_CIPHER_PARAM_PADDING, OSSL_CIPHER_PARAM_IV,
                OSSL_CIPHER_PARAM_UPDATED_IV, OSSL_CIPHER_PARAM_NUM,
                OSSL_CIPHER_PARAM_FIPS_APPROVED_INDICATOR}),
            Names(EVP_CIPHER_gettable_ctx_params(cipher.get())));
  EXPECT_EQ((std::set<std::string>{OSSL_CIPHER_PARAM_PADDING}),
            Names(EVP_CIPHER_settable_ctx_params(cipher.get())));
}

// Each asks for behavior the provider lacks, so dropping one would change the
// result silently. libssl sets tls-version and tls-mac-size on every CBC
// record cipher.
TEST_F(CipherTest, RefusesParametersItCannotHonor) {
  CipherPtr cipher = Fetch(kRequireAwslc);
  ASSERT_TRUE(cipher);
  unsigned int version = 0x0303;
  size_t mac_size = 20;
  unsigned char mac[20] = {0};
  unsigned int num = 3;
  const OSSL_PARAM kRefused[] = {
      OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_TLS_VERSION, &version),
      OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_TLS_MAC_SIZE, &mac_size),
      OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_TLS_MAC, mac,
                                        sizeof(mac)),
      OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_NUM, &num),
  };
  for (const OSSL_PARAM &refused : kRefused) {
    SCOPED_TRACE(refused.key);
    CipherCtxPtr ctx(EVP_CIPHER_CTX_new());
    ASSERT_TRUE(ctx);
    ASSERT_TRUE(EVP_EncryptInit_ex2(ctx.get(), cipher.get(), key_.data(),
                                    iv_.data(), nullptr));
    const OSSL_PARAM params[] = {refused, OSSL_PARAM_construct_end()};
    ERR_clear_error();
    EXPECT_FALSE(EVP_CIPHER_CTX_set_params(ctx.get(), params));
    const std::vector<ErrorRecord> ours = ProviderErrors(DrainErrors());
    ASSERT_EQ(1u, ours.size());
    EXPECT_EQ((unsigned long)AWSLC_PROV_R_INVALID_PARAMETER, ours[0].reason());
    EXPECT_EQ(refused.key, ours[0].data);
  }
}

// Padding reaches AWS-LC: default decrypts our unpadded output only with
// padding off.
TEST_F(CipherTest, HonorsPadding) {
  CipherPtr ours = Fetch(kRequireAwslc);
  CipherPtr theirs = Fetch(kRequireDefault);
  ASSERT_TRUE(ours);
  ASSERT_TRUE(theirs);

  Bytes padded, unpadded, plaintext;
  ASSERT_TRUE(Crypt(ours.get(), 1, key_, iv_, plaintext_, 1, &padded));
  EXPECT_EQ(plaintext_.size() + 16, padded.size());
  ASSERT_TRUE(Crypt(ours.get(), 1, key_, iv_, plaintext_, 0, &unpadded));
  EXPECT_TRUE(Crypt(theirs.get(), 0, key_, iv_, unpadded, 0, &plaintext));
  EXPECT_FALSE(Crypt(theirs.get(), 0, key_, iv_, unpadded, 1, &plaintext));
  ERR_clear_error();

  CipherCtxPtr ctx(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(ctx);
  ASSERT_TRUE(EVP_EncryptInit_ex2(ctx.get(), ours.get(), key_.data(),
                                  iv_.data(), nullptr));
  ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
  unsigned int padding = 1;
  OSSL_PARAM params[] = {
      OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_PADDING, &padding),
      OSSL_PARAM_construct_end()};
  ASSERT_TRUE(EVP_CIPHER_CTX_get_params(ctx.get(), params));
  EXPECT_EQ(0u, padding);
}

// Padding turned off mid-decryption still yields the block a padded update
// withheld, from the next update or from final, as default does. A context run
// to a padded final can then be re-initialized unpadded.
TEST_F(CipherTest, AcceptsUnpaddingMidDecryption) {
  CipherPtr cipher = Fetch(kRequireAwslc);
  ASSERT_TRUE(cipher);
  CipherCtxPtr ctx(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(ctx);
  Bytes out(ciphertext_.size());
  for (int split : {16, 32}) {
    SCOPED_TRACE(split);
    ASSERT_TRUE(EVP_DecryptInit_ex2(ctx.get(), cipher.get(), key_.data(),
                                    iv_.data(), nullptr));
    ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 1));
    int len = 0;
    int n = 0;
    ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), out.data(), &len,
                                  ciphertext_.data(), split));
    ASSERT_EQ(split - 16, len);
    ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
    ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), out.data() + len, &n,
                                  ciphertext_.data() + split,
                                  (int)ciphertext_.size() - split));
    len += n;
    ASSERT_TRUE(EVP_DecryptFinal_ex(ctx.get(), out.data() + len, &n));
    len += n;
    EXPECT_EQ(plaintext_, Bytes(out.begin(), out.begin() + len));
  }

  Bytes in_place = ciphertext_;
  in_place.resize(ciphertext_.size() + 16);
  ASSERT_TRUE(EVP_DecryptInit_ex2(ctx.get(), cipher.get(), key_.data(),
                                  iv_.data(), nullptr));
  ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 1));
  int len = 0;
  int n = 0;
  ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), in_place.data(), &len,
                                in_place.data(), 16));
  ASSERT_EQ(0, len);
  ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
  ASSERT_TRUE(EVP_DecryptUpdate(ctx.get(), in_place.data() + 16, &n,
                                in_place.data() + 16, 16));
  len += n;
  ASSERT_TRUE(EVP_DecryptFinal_ex(ctx.get(), in_place.data() + 16 + len, &n));
  len += n;
  EXPECT_EQ(plaintext_, Bytes(in_place.begin() + 16,
                              in_place.begin() + 16 + len));

  Bytes padded;
  ASSERT_TRUE(Crypt(cipher.get(), 1, key_, iv_, plaintext_, 1, &padded));
  ASSERT_TRUE(EVP_DecryptInit_ex2(ctx.get(), cipher.get(), key_.data(),
                                  iv_.data(), nullptr));
  ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 1));
  ASSERT_TRUE(Stream(ctx.get(), padded, {}, &out));
  EXPECT_EQ(plaintext_, out);
  ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
  ASSERT_TRUE(EVP_DecryptInit_ex2(ctx.get(), nullptr, key_.data(), iv_.data(),
                                  nullptr));
  ASSERT_TRUE(Stream(ctx.get(), ciphertext_, {}, &out));
  EXPECT_EQ(plaintext_, out);
  EXPECT_EQ(0ul, ERR_peek_error());
}

// Key and IV may arrive in separate inits, either first, and a later init on
// the same context restarts it.
TEST_F(CipherTest, InitsKeyAndIvSeparately) {
  CipherPtr cipher = Fetch(kRequireAwslc);
  ASSERT_TRUE(cipher);
  CipherCtxPtr ctx(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(ctx);
  Bytes out;

  ASSERT_TRUE(
      EVP_EncryptInit_ex2(ctx.get(), cipher.get(), nullptr, nullptr, nullptr));
  ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
  ERR_clear_error();
  EXPECT_FALSE(Stream(ctx.get(), plaintext_, {}, &out)) << "ran with no key";
  EXPECT_EQ(1u, ProviderErrors(DrainErrors()).size());

  ASSERT_TRUE(
      EVP_EncryptInit_ex2(ctx.get(), nullptr, nullptr, iv_.data(), nullptr));
  ASSERT_TRUE(
      EVP_EncryptInit_ex2(ctx.get(), nullptr, key_.data(), nullptr, nullptr));
  ASSERT_TRUE(Stream(ctx.get(), plaintext_, {}, &out));
  EXPECT_EQ(ciphertext_, out);

  // CBC restarts from the IV the last init set.
  ASSERT_TRUE(
      EVP_EncryptInit_ex2(ctx.get(), nullptr, nullptr, nullptr, nullptr));
  ASSERT_TRUE(Stream(ctx.get(), plaintext_, {}, &out));
  EXPECT_EQ(ciphertext_, out);

  ASSERT_TRUE(EVP_DecryptInit_ex2(ctx.get(), nullptr, key_.data(), iv_.data(),
                                  nullptr));
  ASSERT_TRUE(Stream(ctx.get(), ciphertext_, {}, &out));
  EXPECT_EQ(plaintext_, out);
  EXPECT_EQ(0ul, ERR_peek_error());
}

// The original IV, the chaining value OpenSSH reads back to carry a stream
// across contexts, and the keystream position, as default reports them.
TEST_F(CipherTest, ReportsStreamStateLikeDefault) {
  for (const char *name : {"AES-128-CBC", "AES-128-CTR"}) {
    SCOPED_TRACE(name);
    CipherPtr ours = Fetch(kRequireAwslc, name);
    CipherPtr theirs = Fetch(kRequireDefault, name);
    ASSERT_TRUE(ours);
    ASSERT_TRUE(theirs);
    const Bytes iv(EVP_CIPHER_get_iv_length(ours.get()), 0x5c);
    CipherCtxPtr mine = EncryptPartially(ours.get(), iv);
    CipherCtxPtr reference = EncryptPartially(theirs.get(), iv);
    ASSERT_TRUE(mine);
    ASSERT_TRUE(reference);
    unsigned char original[16], updated[16], expected[16];
    ASSERT_TRUE(
        EVP_CIPHER_CTX_get_updated_iv(reference.get(), expected, iv.size()));

    ERR_clear_error();
    ASSERT_TRUE(EVP_CIPHER_CTX_get_original_iv(mine.get(), original, iv.size()));
    EXPECT_EQ(iv, Bytes(original, original + iv.size()));
    ASSERT_TRUE(EVP_CIPHER_CTX_get_updated_iv(mine.get(), updated, iv.size()));
    EXPECT_EQ(Bytes(expected, expected + iv.size()),
              Bytes(updated, updated + iv.size()));
    EXPECT_EQ(EVP_CIPHER_CTX_get_num(reference.get()),
              EVP_CIPHER_CTX_get_num(mine.get()));

    // The deprecated EVP_CIPHER_CTX_iv asks for a pointer instead.
    const unsigned char *pointer = nullptr;
    OSSL_PARAM params[] = {
        OSSL_PARAM_construct_octet_ptr(OSSL_CIPHER_PARAM_UPDATED_IV,
                                       (void **)&pointer, iv.size()),
        OSSL_PARAM_construct_end()};
    ASSERT_TRUE(EVP_CIPHER_CTX_get_params(mine.get(), params));
    ASSERT_NE(nullptr, pointer);
    EXPECT_EQ(Bytes(updated, updated + iv.size()),
              Bytes(pointer, pointer + iv.size()));
    EXPECT_EQ(0ul, ERR_peek_error());
  }
}

TEST_F(CipherTest, DuplicatesMidStream) {
  CipherPtr cipher = Fetch(kRequireAwslc);
  ASSERT_TRUE(cipher);
  CipherCtxPtr ctx(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(ctx);
  ASSERT_TRUE(EVP_EncryptInit_ex2(ctx.get(), cipher.get(), key_.data(),
                                  iv_.data(), nullptr));
  ASSERT_TRUE(EVP_CIPHER_CTX_set_padding(ctx.get(), 0));
  unsigned char head[32];
  int head_len = 0;
  ASSERT_TRUE(
      EVP_EncryptUpdate(ctx.get(), head, &head_len, plaintext_.data(), 7));

  CipherCtxPtr copy(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(copy);
  ASSERT_TRUE(EVP_CIPHER_CTX_copy(copy.get(), ctx.get()));
  const Bytes rest(plaintext_.begin() + 7, plaintext_.end());
  Bytes from_original, from_copy;
  ASSERT_TRUE(Stream(ctx.get(), rest, {}, &from_original));
  ASSERT_TRUE(Stream(copy.get(), rest, {}, &from_copy));
  EXPECT_EQ(ciphertext_, from_original);
  EXPECT_EQ(ciphertext_, from_copy);
}

// The first error AWS-LC raises on the cipher path, filed under the provider's
// private library.
TEST_F(CipherTest, BadDecryptReturnsZeroWithAwslcReason) {
  CipherPtr cipher = Fetch(kRequireAwslc);
  ASSERT_TRUE(cipher);
  Bytes padded, out;
  ASSERT_TRUE(Crypt(cipher.get(), 1, key_, iv_, plaintext_, 1, &padded));
  Bytes wrong_key = key_;
  wrong_key[0] ^= 1;

  ERR_clear_error();
  EXPECT_FALSE(Crypt(cipher.get(), 0, wrong_key, iv_, padded, 1, &out));
  const std::vector<ErrorRecord> all = DrainErrors();
  const std::vector<ErrorRecord> ours = ProviderErrors(all);
  ASSERT_EQ(1u, ours.size());
  EXPECT_EQ((unsigned long)AWSLC_PROV_ERROR_REASON(kAwslcLibCipher,
                                                   kAwslcCipherBadDecrypt),
            ours[0].reason());
  EXPECT_NE(std::string::npos, ours[0].data.find("BAD_DECRYPT"))
      << ours[0].data;
  EXPECT_EQ(all.size(), ours.size()) << "a record escaped the private library";
}

// Final and the one-shot EVP_Cipher are where AWS-LC decides approval.
TEST_F(CipherTest, ReportsFipsIndicatorByEntryPoint) {
  CipherPtr cipher = Fetch(kRequireAwslc);
  ASSERT_TRUE(cipher);

  CipherCtxPtr streamed(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(streamed);
  ASSERT_TRUE(EVP_EncryptInit_ex2(streamed.get(), cipher.get(), key_.data(),
                                  iv_.data(), nullptr));
  Bytes out;
  ASSERT_TRUE(Stream(streamed.get(), plaintext_, {}, &out));
  EXPECT_EQ(kFipsBuild, FipsIndicator(streamed.get()));

  CipherCtxPtr one_shot(EVP_CIPHER_CTX_new());
  ASSERT_TRUE(one_shot);
  ASSERT_TRUE(EVP_EncryptInit_ex2(one_shot.get(), cipher.get(), key_.data(),
                                  iv_.data(), nullptr));
  out.assign(plaintext_.size(), 0);
  ASSERT_EQ(static_cast<int>(plaintext_.size()),
            EVP_Cipher(one_shot.get(), out.data(), plaintext_.data(),
                       plaintext_.size()));
  EXPECT_EQ(ciphertext_, out);
  EXPECT_EQ(kFipsBuild, FipsIndicator(one_shot.get()));
}

}  // namespace
}  // namespace awslc_provider_test
