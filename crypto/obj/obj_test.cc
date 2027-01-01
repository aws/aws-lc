// Copyright (c) 2016, Google Inc.
// SPDX-License-Identifier: ISC

#include <gtest/gtest.h>

#include <string>
#include <vector>

#include <openssl/asn1.h>
#include <openssl/bytestring.h>
#include <openssl/crypto.h>
#include <openssl/err.h>
#include <openssl/obj.h>

#if defined(OPENSSL_THREADS)
#include <atomic>
#include <thread>
#endif

#include "../internal.h"


TEST(ObjTest, TestBasic) {
  static const int kNID = NID_sha256WithRSAEncryption;
  static const char kShortName[] = "RSA-SHA256";
  static const char kLongName[] = "sha256WithRSAEncryption";
  static const char kText[] = "1.2.840.113549.1.1.11";
  static const uint8_t kDER[] = {
      0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b,
  };

  CBS cbs;
  CBS_init(&cbs, kDER, sizeof(kDER));
  ASSERT_EQ(kNID, OBJ_cbs2nid(&cbs));
  ASSERT_EQ(kNID, OBJ_sn2nid(kShortName));
  ASSERT_EQ(kNID, OBJ_ln2nid(kLongName));
  ASSERT_EQ(kNID, OBJ_txt2nid(kShortName));
  ASSERT_EQ(kNID, OBJ_txt2nid(kLongName));
  ASSERT_EQ(kNID, OBJ_txt2nid(kText));

  ASSERT_STREQ(kShortName, OBJ_nid2sn(kNID));
  ASSERT_STREQ(kLongName, OBJ_nid2ln(kNID));

  ASSERT_EQ(NID_undef, OBJ_sn2nid("this is not an OID"));
  ASSERT_EQ(NID_undef, OBJ_ln2nid("this is not an OID"));
  ASSERT_EQ(NID_undef, OBJ_txt2nid("this is not an OID"));

  CBS_init(&cbs, NULL, 0);
  ASSERT_EQ(NID_undef, OBJ_cbs2nid(&cbs));

  // 1.2.840.113554.4.1.72585.2 (https://davidben.net/oid).
  static const uint8_t kUnknownDER[] = {
      0x2a, 0x86, 0x48, 0x86, 0xf7, 0x12, 0x04, 0x01, 0x84, 0xb7, 0x09, 0x02,
  };
  CBS_init(&cbs, kUnknownDER, sizeof(kUnknownDER));
  ASSERT_EQ(NID_undef, OBJ_cbs2nid(&cbs));

  EXPECT_EQ(NID_undef, OBJ_sn2nid("UNDEF"));
  EXPECT_EQ(NID_undef, OBJ_ln2nid("undefined"));
  EXPECT_EQ(OBJ_get_undef(), OBJ_nid2obj(NID_undef));
}

// NID_ct_precert_scts (RFC 6962, section 3.3) is registered only so that
// certificate printers show its name instead of a raw OID.
TEST(ObjTest, CTPrecertSCTs) {
  static const int kNID = NID_ct_precert_scts;
  static const char kShortName[] = "ct_precert_scts";
  static const char kLongName[] = "CT Precertificate SCTs";
  static const char kText[] = "1.3.6.1.4.1.11129.2.4.2";
  static const uint8_t kDER[] = {
      0x2b, 0x06, 0x01, 0x04, 0x01, 0xd6, 0x79, 0x02, 0x04, 0x02,
  };

  CBS cbs;
  CBS_init(&cbs, kDER, sizeof(kDER));
  EXPECT_EQ(kNID, OBJ_cbs2nid(&cbs));
  EXPECT_EQ(kNID, OBJ_sn2nid(kShortName));
  EXPECT_EQ(kNID, OBJ_ln2nid(kLongName));
  EXPECT_EQ(kNID, OBJ_txt2nid(kShortName));
  EXPECT_EQ(kNID, OBJ_txt2nid(kLongName));
  EXPECT_EQ(kNID, OBJ_txt2nid(kText));

  EXPECT_STREQ(kShortName, OBJ_nid2sn(kNID));
  EXPECT_STREQ(kLongName, OBJ_nid2ln(kNID));

  // OBJ_obj2txt prefers the long name over the dotted OID, which is what
  // X509V3_extensions_print uses for the extension label.
  char buf[32];
  ASSERT_GT(OBJ_obj2txt(buf, sizeof(buf), OBJ_nid2obj(kNID), 0), 0);
  EXPECT_STREQ(kLongName, buf);
}

// ML-DSA uses the compact "MLDSAxx" short name but the OpenSSL 3.5 long name
// "ML-DSA-xx" (see crypto/obj/objects.txt). Both spellings must resolve, so
// that callers written against OpenSSL 3.5 interoperate while existing callers
// using the short name keep working.
TEST(ObjTest, MLDSANames) {
  const struct {
    int nid;
    const char *short_name;
    const char *long_name;
  } kMLDSA[] = {
      {NID_MLDSA44, "MLDSA44", "ML-DSA-44"},
      {NID_MLDSA65, "MLDSA65", "ML-DSA-65"},
      {NID_MLDSA87, "MLDSA87", "ML-DSA-87"},
  };
  for (const auto &t : kMLDSA) {
    SCOPED_TRACE(t.long_name);
    EXPECT_STREQ(t.short_name, OBJ_nid2sn(t.nid));
    EXPECT_STREQ(t.long_name, OBJ_nid2ln(t.nid));
    // The OpenSSL 3.5 long name resolves back to the NID.
    EXPECT_EQ(t.nid, OBJ_ln2nid(t.long_name));
    EXPECT_EQ(t.nid, OBJ_txt2nid(t.long_name));
    // The short name still resolves, for backward compatibility.
    EXPECT_EQ(t.nid, OBJ_sn2nid(t.short_name));
    EXPECT_EQ(t.nid, OBJ_txt2nid(t.short_name));
    // OBJ_obj2txt prefers the long name, so printing an ML-DSA key or
    // signature algorithm (e.g. via X509_print) shows the OpenSSL 3.5 name.
    char buf[32];
    ASSERT_GT(OBJ_obj2txt(buf, sizeof(buf), OBJ_nid2obj(t.nid), 0), 0);
    EXPECT_STREQ(t.long_name, buf);
  }
}

// SLH-DSA and HashSLH-DSA use the OpenSSL 3.5 names.
TEST(ObjTest, SLHDSANames) {
  const struct {
    int nid;
    const char *short_name;
    const char *long_name;
    const char *oid;
  } kSLHDSA[] = {
      {NID_SLH_DSA_SHAKE_128s, "id-slh-dsa-shake-128s", "SLH-DSA-SHAKE-128s",
       "2.16.840.1.101.3.4.3.26"},
      {NID_SLH_DSA_SHAKE_192s, "id-slh-dsa-shake-192s", "SLH-DSA-SHAKE-192s",
       "2.16.840.1.101.3.4.3.28"},
      {NID_SLH_DSA_SHAKE_256s, "id-slh-dsa-shake-256s", "SLH-DSA-SHAKE-256s",
       "2.16.840.1.101.3.4.3.30"},
      {NID_SLH_DSA_SHAKE_128s_WITH_SHAKE128,
       "id-hash-slh-dsa-shake-128s-with-shake128",
       "SLH-DSA-SHAKE-128s-WITH-SHAKE128", "2.16.840.1.101.3.4.3.41"},
      {NID_SLH_DSA_SHAKE_192s_WITH_SHAKE256,
       "id-hash-slh-dsa-shake-192s-with-shake256",
       "SLH-DSA-SHAKE-192s-WITH-SHAKE256", "2.16.840.1.101.3.4.3.43"},
      {NID_SLH_DSA_SHAKE_256s_WITH_SHAKE256,
       "id-hash-slh-dsa-shake-256s-with-shake256",
       "SLH-DSA-SHAKE-256s-WITH-SHAKE256", "2.16.840.1.101.3.4.3.45"},
  };
  for (const auto &t : kSLHDSA) {
    SCOPED_TRACE(t.long_name);
    EXPECT_STREQ(t.short_name, OBJ_nid2sn(t.nid));
    EXPECT_STREQ(t.long_name, OBJ_nid2ln(t.nid));
    EXPECT_EQ(t.nid, OBJ_txt2nid(t.short_name));
    EXPECT_EQ(t.nid, OBJ_txt2nid(t.long_name));
    EXPECT_EQ(t.nid, OBJ_txt2nid(t.oid));
    char buf[64];
    ASSERT_GT(OBJ_obj2txt(buf, sizeof(buf), OBJ_nid2obj(t.nid), 0), 0);
    EXPECT_STREQ(t.long_name, buf);
    ASSERT_GT(OBJ_obj2txt(buf, sizeof(buf), OBJ_nid2obj(t.nid), 1), 0);
    EXPECT_STREQ(t.oid, buf);
  }
}

// SLH-DSA and HashSLH-DSA signature algorithms are their own key types, with
// no separate digest.
TEST(ObjTest, SLHDSASignatureAlgorithms) {
  for (int nid : {NID_SLH_DSA_SHAKE_128s, NID_SLH_DSA_SHAKE_192s,
                  NID_SLH_DSA_SHAKE_256s, NID_SLH_DSA_SHAKE_128s_WITH_SHAKE128,
                  NID_SLH_DSA_SHAKE_192s_WITH_SHAKE256,
                  NID_SLH_DSA_SHAKE_256s_WITH_SHAKE256}) {
    SCOPED_TRACE(nid);
    int digest_nid, pkey_nid;
    ASSERT_TRUE(OBJ_find_sigid_algs(nid, &digest_nid, &pkey_nid));
    EXPECT_EQ(digest_nid, NID_undef);
    EXPECT_EQ(pkey_nid, nid);
    int sign_nid;
    ASSERT_TRUE(OBJ_find_sigid_by_algs(&sign_nid, NID_undef, nid));
    EXPECT_EQ(sign_nid, nid);
  }
}

TEST(ObjTest, TestSignatureAlgorithms) {
  int digest_nid, pkey_nid;
  ASSERT_TRUE(OBJ_find_sigid_algs(NID_sha256WithRSAEncryption, &digest_nid,
                                  &pkey_nid));
  ASSERT_EQ(digest_nid, NID_sha256);
  ASSERT_EQ(pkey_nid, NID_rsaEncryption);

  ASSERT_FALSE(OBJ_find_sigid_algs(NID_sha256, &digest_nid, &pkey_nid));

  int sign_nid;
  ASSERT_TRUE(OBJ_find_sigid_by_algs(&sign_nid, NID_sha256, NID_rsaEncryption));
  ASSERT_EQ(sign_nid, NID_sha256WithRSAEncryption);
  ASSERT_FALSE(OBJ_find_sigid_by_algs(&sign_nid, NID_dsa, NID_rsaEncryption));

  // Every digest RSA PKCS#1 signs with has a signature algorithm that maps
  // back to it.
  for (int md_nid : {NID_md5, NID_sha1, NID_sha224, NID_sha256, NID_sha384,
                     NID_sha512, NID_sha512_224, NID_sha512_256, NID_sha3_224,
                     NID_sha3_256, NID_sha3_384, NID_sha3_512}) {
    SCOPED_TRACE(OBJ_nid2sn(md_nid));
    ASSERT_TRUE(OBJ_find_sigid_by_algs(&sign_nid, md_nid, NID_rsaEncryption));
    ASSERT_TRUE(OBJ_find_sigid_algs(sign_nid, &digest_nid, &pkey_nid));
    EXPECT_EQ(md_nid, digest_nid);
    EXPECT_EQ(NID_rsaEncryption, pkey_nid);
  }
}

static bool ExpectObj2Txt(const uint8_t *der, size_t der_len,
                          bool always_return_oid, const char *expected) {
  bssl::UniquePtr<ASN1_OBJECT> obj(
      ASN1_OBJECT_create(NID_undef, der, static_cast<int>(der_len),
                         /*sn=*/nullptr, /*ln=*/nullptr));
  if (!obj) {
    return false;
  }

  int expected_len = static_cast<int>(strlen(expected));

  int len = OBJ_obj2txt(nullptr, 0, obj.get(), always_return_oid);
  if (len != expected_len) {
    fprintf(stderr,
            "OBJ_obj2txt of %s with out_len = 0 returned %d, wanted %d.\n",
            expected, len, expected_len);
    return false;
  }

  char short_buf[1];
  OPENSSL_memset(short_buf, 0xff, sizeof(short_buf));
  len = OBJ_obj2txt(short_buf, sizeof(short_buf), obj.get(), always_return_oid);
  if (len != expected_len) {
    fprintf(stderr,
            "OBJ_obj2txt of %s with out_len = 1 returned %d, wanted %d.\n",
            expected, len, expected_len);
    return false;
  }

  if (OPENSSL_memchr(short_buf, '\0', sizeof(short_buf)) == nullptr) {
    fprintf(stderr,
            "OBJ_obj2txt of %s with out_len = 1 did not NUL-terminate the "
            "output.\n",
            expected);
    return false;
  }

  char buf[256];
  len = OBJ_obj2txt(buf, sizeof(buf), obj.get(), always_return_oid);
  if (len != expected_len) {
    fprintf(stderr,
            "OBJ_obj2txt of %s with out_len = 256 returned %d, wanted %d.\n",
            expected, len, expected_len);
    return false;
  }

  if (strcmp(buf, expected) != 0) {
    fprintf(stderr, "OBJ_obj2txt returned \"%s\"; wanted \"%s\".\n", buf,
            expected);
    return false;
  }

  return true;
}

TEST(ObjTest, TestObj2Txt) {
  // kSHA256WithRSAEncryption is the DER representation of
  // 1.2.840.113549.1.1.11, id-sha256WithRSAEncryption.
  static const uint8_t kSHA256WithRSAEncryption[] = {
      0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b,
  };

  // kBasicConstraints is the DER representation of 2.5.29.19,
  // id-basicConstraints.
  static const uint8_t kBasicConstraints[] = {
      0x55, 0x1d, 0x13,
  };

  // kTestOID is the DER representation of 1.2.840.113554.4.1.72585.0,
  // from https://davidben.net/oid.
  static const uint8_t kTestOID[] = {
      0x2a, 0x86, 0x48, 0x86, 0xf7, 0x12, 0x04, 0x01, 0x84, 0xb7, 0x09, 0x00,
  };

  ASSERT_TRUE(
      ExpectObj2Txt(kSHA256WithRSAEncryption, sizeof(kSHA256WithRSAEncryption),
                    true /* don't return name */, "1.2.840.113549.1.1.11"));
  ASSERT_TRUE(
      ExpectObj2Txt(kSHA256WithRSAEncryption, sizeof(kSHA256WithRSAEncryption),
                    false /* return name */, "sha256WithRSAEncryption"));
  ASSERT_TRUE(ExpectObj2Txt(kBasicConstraints, sizeof(kBasicConstraints),
                            true /* don't return name */, "2.5.29.19"));
  ASSERT_TRUE(ExpectObj2Txt(kBasicConstraints, sizeof(kBasicConstraints),
                            false /* return name */,
                            "X509v3 Basic Constraints"));
  ASSERT_TRUE(ExpectObj2Txt(kTestOID, sizeof(kTestOID),
                            true /* don't return name */,
                            "1.2.840.113554.4.1.72585.0"));
  ASSERT_TRUE(ExpectObj2Txt(kTestOID, sizeof(kTestOID), false /* return name */,
                            "1.2.840.113554.4.1.72585.0"));
  // Python depends on the empty OID successfully encoding as the empty
  // string.
  ASSERT_TRUE(ExpectObj2Txt(nullptr, 0, false /* return name */, ""));
  ASSERT_TRUE(ExpectObj2Txt(nullptr, 0, true /* don't return name */, ""));

  // kNonMinimalOID is kBasicConstraints with the final component non-minimally
  // encoded.
  static const uint8_t kNonMinimalOID[] = {0x55, 0x1d, 0x80, 0x13};
  bssl::UniquePtr<ASN1_OBJECT> obj(
      ASN1_OBJECT_create(NID_undef, kNonMinimalOID, sizeof(kNonMinimalOID),
                         /*sn=*/nullptr, /*ln=*/nullptr));
  ASSERT_TRUE(obj);
  ASSERT_EQ(-1, OBJ_obj2txt(NULL, 0, obj.get(), 0));

  // kOverflowOID is the DER representation of
  // 1.2.840.113554.4.1.72585.18446744073709551616. (The final value is 2^64.)
  static const uint8_t kOverflowOID[] = {
      0x2a, 0x86, 0x48, 0x86, 0xf7, 0x12, 0x04, 0x01, 0x84, 0xb7, 0x09,
      0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00,
  };
  obj.reset(ASN1_OBJECT_create(NID_undef, kOverflowOID, sizeof(kOverflowOID),
                               /*sn=*/nullptr, /*ln=*/nullptr));
  ASSERT_TRUE(obj);
  ASSERT_EQ(-1, OBJ_obj2txt(NULL, 0, obj.get(), 0));

  // kInvalidOID is a mis-encoded version of kBasicConstraints with the final
  // octet having the high bit set.
  static const uint8_t kInvalidOID[] = {0x55, 0x1d, 0x93};
  obj.reset(ASN1_OBJECT_create(NID_undef, kInvalidOID, sizeof(kInvalidOID),
                               /*sn=*/nullptr, /*ln=*/nullptr));
  ASSERT_TRUE(obj);
  ASSERT_EQ(-1, OBJ_obj2txt(NULL, 0, obj.get(), 0));
}

// ExpectCreateFails checks that |OBJ_create| refuses the arguments because
// they are already registered.
static void ExpectCreateFails(const char *oid, const char *sn, const char *ln) {
  SCOPED_TRACE(oid);
  ERR_clear_error();
  EXPECT_EQ(NID_undef, OBJ_create(oid, sn, ln));
  uint32_t err = ERR_get_error();
  EXPECT_EQ(ERR_LIB_OBJ, ERR_GET_LIB(err));
  EXPECT_EQ(OBJ_R_OID_EXISTS, ERR_GET_REASON(err));
}

// Lookups search the built-in table before run-time added objects, which is
// only correct if |OBJ_create| can never shadow a built-in OID or name.
TEST(ObjTest, CreateRejectsExisting) {
  // 2.5.29.15, id-ce-keyUsage.
  static const uint8_t kKeyUsage[] = {0x55, 0x1d, 0x0f};

  // A built-in OID, short name or long name cannot be registered again.
  ExpectCreateFails("2.5.29.15", "objtest shadow KU", "objtest shadow KU long");
  ExpectCreateFails("1.2.840.113554.4.1.72585.1020", "CN", "objtest ln 1020");
  ExpectCreateFails("1.2.840.113554.4.1.72585.1021", "objtest sn 1021",
                    "commonName");

  CBS cbs;
  CBS_init(&cbs, kKeyUsage, sizeof(kKeyUsage));
  EXPECT_EQ(NID_key_usage, OBJ_cbs2nid(&cbs));
  EXPECT_EQ(NID_commonName, OBJ_sn2nid("CN"));
  EXPECT_EQ(NID_commonName, OBJ_ln2nid("commonName"));
  EXPECT_EQ(NID_undef, OBJ_sn2nid("objtest shadow KU"));

  // An added object is found by every lookup...
  int nid = OBJ_create("1.2.840.113554.4.1.72585.1022", "objtest sn 1022",
                       "objtest ln 1022");
  ASSERT_NE(NID_undef, nid);
  // 1.2.840.113554.4.1.72585.1022
  static const uint8_t kAdded[] = {0x2a, 0x86, 0x48, 0x86, 0xf7, 0x12, 0x04,
                                   0x01, 0x84, 0xb7, 0x09, 0x87, 0x7e};
  CBS_init(&cbs, kAdded, sizeof(kAdded));
  EXPECT_EQ(nid, OBJ_cbs2nid(&cbs));
  EXPECT_EQ(nid, OBJ_txt2nid("1.2.840.113554.4.1.72585.1022"));
  EXPECT_EQ(nid, OBJ_sn2nid("objtest sn 1022"));
  EXPECT_EQ(nid, OBJ_ln2nid("objtest ln 1022"));
  EXPECT_STREQ("objtest sn 1022", OBJ_nid2sn(nid));

  // ...and cannot be registered a second time under any of its values.
  ExpectCreateFails("1.2.840.113554.4.1.72585.1022", "objtest sn 1022b",
                    "objtest ln 1022b");
  ExpectCreateFails("1.2.840.113554.4.1.72585.1023", "objtest sn 1022",
                    "objtest ln 1023");
  ExpectCreateFails("1.2.840.113554.4.1.72585.1024", "objtest sn 1024",
                    "objtest ln 1022");
  EXPECT_EQ(nid, OBJ_cbs2nid(&cbs));
  EXPECT_EQ(NID_undef, OBJ_sn2nid("objtest sn 1023"));
}

// ExpectCreateReturns checks that |OBJ_create| returns |expected| without
// adding anything to the error queue.
static void ExpectCreateReturns(int expected, const char *oid, const char *sn,
                                const char *ln) {
  SCOPED_TRACE(oid);
  ERR_clear_error();
  EXPECT_EQ(expected, OBJ_create(oid, sn, ln));
  EXPECT_EQ(0u, ERR_peek_error());
}

// Registering exactly what is already registered returns the existing NID
// rather than failing. This adds nothing to the tables, so nothing can shadow.
TEST(ObjTest, CreateRepeatReturnsExisting) {
  // A built-in object under its own names. 1.2.840.113549.1.9.2 is
  // unstructuredName, whose short and long names are both "unstructuredName".
  ExpectCreateReturns(NID_pkcs9_unstructuredName, "1.2.840.113549.1.9.2",
                      "unstructuredName", "unstructuredName");
  // NULL names do not need to match.
  ExpectCreateReturns(NID_key_usage, "2.5.29.15", nullptr, nullptr);
  ExpectCreateReturns(NID_commonName, "2.5.4.3", "CN", nullptr);
  ExpectCreateReturns(NID_commonName, "2.5.4.3", nullptr, "commonName");
  // A built-in OID under a different built-in object's name is a conflict.
  ExpectCreateFails("2.5.4.3", "keyUsage", nullptr);
  // So is the object's own long name passed as its short name, or vice versa.
  ExpectCreateFails("2.5.4.3", "commonName", nullptr);
  ExpectCreateFails("2.5.4.3", nullptr, "CN");

  // A run-time added object, registered again as a caller would on every use.
  const char *kOID = "1.2.840.113554.4.1.72585.1030";
  int nid = OBJ_create(kOID, "objtest sn 1030", "objtest ln 1030");
  ASSERT_NE(NID_undef, nid);
  for (int i = 0; i < 3; i++) {
    ExpectCreateReturns(nid, kOID, "objtest sn 1030", "objtest ln 1030");
  }
  ExpectCreateReturns(nid, kOID, nullptr, nullptr);
  ExpectCreateReturns(nid, kOID, "objtest sn 1030", nullptr);
  EXPECT_EQ(nid, OBJ_txt2nid(kOID));
  EXPECT_STREQ("objtest sn 1030", OBJ_nid2sn(nid));
  EXPECT_STREQ("objtest ln 1030", OBJ_nid2ln(nid));

  // An object added without names cannot later be given one.
  const char *kNoNamesOID = "1.2.840.113554.4.1.72585.1031";
  int no_names_nid = OBJ_create(kNoNamesOID, nullptr, nullptr);
  ASSERT_NE(NID_undef, no_names_nid);
  ExpectCreateReturns(no_names_nid, kNoNamesOID, nullptr, nullptr);
  ExpectCreateFails(kNoNamesOID, "objtest sn 1031", nullptr);
  EXPECT_EQ(nullptr, OBJ_nid2sn(no_names_nid));
}

// Repeated and refused calls must not consume NIDs.
TEST(ObjTest, CreateDoesNotConsumeNIDsOnRepeat) {
  int first = OBJ_create("1.2.840.113554.4.1.72585.1040", "objtest sn 1040",
                         "objtest ln 1040");
  ASSERT_NE(NID_undef, first);
  for (int i = 0; i < 10; i++) {
    EXPECT_EQ(first, OBJ_create("1.2.840.113554.4.1.72585.1040",
                                "objtest sn 1040", "objtest ln 1040"));
    EXPECT_EQ(NID_undef, OBJ_create("1.2.840.113554.4.1.72585.1041",
                                    "objtest sn 1040", "objtest ln 1041"));
    EXPECT_EQ(NID_undef, OBJ_create("2.5.29.15", "objtest sn 1041b", nullptr));
  }
  ERR_clear_error();
  EXPECT_EQ(first + 1, OBJ_create("1.2.840.113554.4.1.72585.1042",
                                  "objtest sn 1042", "objtest ln 1042"));
}

#if defined(OPENSSL_THREADS)
// Lookups that skip |global_added_lock| for built-in objects must still be
// safe against concurrent |OBJ_create|. Run under TSan to be meaningful.
TEST(ObjTest, ConcurrentCreateAndLookup) {
  // |static| so the lambdas below can use these without capturing them. MSVC
  // rejects an uncaptured non-static constexpr local (C3493), and Clang warns
  // that capturing one is unnecessary.
  static constexpr int kWriters = 4, kPerWriter = 50, kReaders = 4;
  static const uint8_t kKeyUsage[] = {0x55, 0x1d, 0x0f};
  std::atomic<bool> done{false};
  std::vector<std::thread> threads;
  for (int w = 0; w < kWriters; w++) {
    threads.emplace_back([w] {
      for (int i = 0; i < kPerWriter; i++) {
        int n = 2000 + w * kPerWriter + i;
        std::string oid = "1.2.840.113554.4.1.72585." + std::to_string(n);
        std::string sn = "objtest mt sn " + std::to_string(n);
        std::string ln = "objtest mt ln " + std::to_string(n);
        int nid = OBJ_create(oid.c_str(), sn.c_str(), ln.c_str());
        EXPECT_NE(NID_undef, nid);
        EXPECT_EQ(nid, OBJ_txt2nid(oid.c_str()));
      }
    });
  }
  for (int r = 0; r < kReaders; r++) {
    threads.emplace_back([&] {
      while (!done.load()) {
        CBS cbs;
        CBS_init(&cbs, kKeyUsage, sizeof(kKeyUsage));
        EXPECT_EQ(NID_key_usage, OBJ_cbs2nid(&cbs));
        EXPECT_EQ(NID_commonName, OBJ_sn2nid("CN"));
        // Misses fall through to the locked added-object tables.
        EXPECT_EQ(NID_undef, OBJ_sn2nid("objtest mt missing"));
        OBJ_txt2nid("1.2.840.113554.4.1.72585.2000");
      }
    });
  }
  for (int w = 0; w < kWriters; w++) {
    threads[w].join();
  }
  done = true;
  for (size_t i = kWriters; i < threads.size(); i++) {
    threads[i].join();
  }
}

// Racing registrations of the same object must all get the same NID.
TEST(ObjTest, ConcurrentRepeatCreate) {
  constexpr int kThreads = 8;
  int nids[kThreads];
  std::vector<std::thread> threads;
  for (int t = 0; t < kThreads; t++) {
    threads.emplace_back([t, &nids] {
      nids[t] = OBJ_create("1.2.840.113554.4.1.72585.3000", "objtest sn 3000",
                           "objtest ln 3000");
    });
  }
  for (auto &thread : threads) {
    thread.join();
  }
  ASSERT_NE(NID_undef, nids[0]);
  for (int t = 1; t < kThreads; t++) {
    EXPECT_EQ(nids[0], nids[t]);
  }
  EXPECT_EQ(nids[0], OBJ_txt2nid("1.2.840.113554.4.1.72585.3000"));
}
#endif
