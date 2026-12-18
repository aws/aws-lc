// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC


// ssl_test_ticket_aead_failure_mode enumerates the possible ways in which the
// test |SSL_TICKET_AEAD_METHOD| can fail.

#include <gtest/gtest.h>

#include <tuple>
#include <vector>

#include "../crypto/test/file_util.h"
#include "../crypto/test/test_util.h"
#include "internal.h"
#include "ssl_common_test.h"

BSSL_NAMESPACE_BEGIN


struct ExpectedCipher {
  unsigned long id;
  int in_group_flag;
};

struct CipherTest {
  // The rule string to apply.
  const char *rule;
  // The list of expected ciphers, in order.
  std::vector<ExpectedCipher> expected;
  // True if this cipher list should fail in strict mode.
  bool strict_fail;
};

struct CurveTest {
  // The rule string to apply.
  const char *rule;
  // The list of expected curves, in order.
  std::vector<uint16_t> expected;
};


static const CipherTest kCipherTests[] = {
    // Selecting individual ciphers should work.
    {
        "ECDHE-ECDSA-CHACHA20-POLY1305:"
        "ECDHE-RSA-CHACHA20-POLY1305:"
        "ECDHE-ECDSA-AES128-GCM-SHA256:"
        "ECDHE-RSA-AES128-SHA256:"
        "ECDHE-RSA-AES128-GCM-SHA256",
        {
            {TLS1_CK_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // + reorders selected ciphers to the end, keeping their relative order.
    {
        "ECDHE-ECDSA-CHACHA20-POLY1305:"
        "ECDHE-RSA-CHACHA20-POLY1305:"
        "ECDHE-ECDSA-AES128-GCM-SHA256:"
        "ECDHE-RSA-AES128-GCM-SHA256:"
        "+aRSA",
        {
            {TLS1_CK_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // ! banishes ciphers from future selections.
    {
        "!aRSA:"
        "ECDHE-ECDSA-CHACHA20-POLY1305:"
        "ECDHE-RSA-CHACHA20-POLY1305:"
        "ECDHE-ECDSA-AES128-GCM-SHA256:"
        "ECDHE-RSA-AES128-GCM-SHA256",
        {
            {TLS1_CK_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // Multiple masks can be ANDed in a single rule.
    {
        "kRSA+AESGCM+AES128",
        {
            {TLS1_CK_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // - removes selected ciphers, but preserves their order for future
    // selections. Select AES_128_GCM, but order the key exchanges RSA,
    // ECDHE_RSA.
    {
        "ALL:-kECDHE:"
        "-kRSA:-ALL:"
        "AESGCM+AES128+aRSA",
        {
            {TLS1_CK_RSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // Unknown selectors are no-ops, except in strict mode.
    {
        "ECDHE-ECDSA-CHACHA20-POLY1305:"
        "ECDHE-RSA-CHACHA20-POLY1305:"
        "ECDHE-ECDSA-AES128-GCM-SHA256:"
        "ECDHE-RSA-AES128-GCM-SHA256:"
        "BOGUS1",
        {
            {TLS1_CK_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        true,
    },
    // Unknown selectors are no-ops, except in strict mode.
    {
        "ECDHE-ECDSA-CHACHA20-POLY1305:"
        "ECDHE-RSA-CHACHA20-POLY1305:"
        "ECDHE-ECDSA-AES128-GCM-SHA256:"
        "ECDHE-RSA-AES128-GCM-SHA256:"
        "-BOGUS2:+BOGUS3:!BOGUS4",
        {
            {TLS1_CK_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        true,
    },
    // Square brackets specify equi-preference groups.
    {
        "[ECDHE-ECDSA-CHACHA20-POLY1305|ECDHE-ECDSA-AES128-GCM-SHA256]:"
        "[ECDHE-RSA-CHACHA20-POLY1305]:"
        "ECDHE-RSA-AES128-GCM-SHA256",
        {
            {TLS1_CK_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256, 1},
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // Standard names may be used instead of OpenSSL names.
    {
        "[TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256|"
        "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256]:"
        "[TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256]:"
        "TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256",
        {
            {TLS1_CK_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256, 1},
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // @STRENGTH performs a stable strength-sort of the selected ciphers and
    // only the selected ciphers.
    {
        // To simplify things, banish all but {ECDHE_RSA,RSA} x
        // {CHACHA20,AES_256_CBC,AES_128_CBC} x SHA1.
        "!AESGCM:!3DES:"
        // Order some ciphers backwards by strength.
        "ALL:-CHACHA20:-AES256:-AES128:-ALL:"
        // Select ECDHE ones and sort them by strength. Ties should resolve
        // based on the order above.
        "kECDHE:@STRENGTH:-ALL:"
        // Now bring back everything uses RSA. ECDHE_RSA should be first, sorted
        // by strength. Then RSA, backwards by strength.
        "aRSA",
        {
            {TLS1_CK_ECDHE_RSA_WITH_AES_256_CBC_SHA, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_256_SHA384, 0},
            {TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_CBC_SHA, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_SHA256, 0},
            {TLS1_CK_RSA_WITH_AES_128_SHA, 0},
            {TLS1_CK_RSA_WITH_AES_128_SHA256, 0},
            {TLS1_CK_RSA_WITH_AES_256_SHA, 0},
        },
        false,
    },
    // Additional masks after @STRENGTH get silently discarded.
    //
    // TODO(davidben): Make this an error. If not silently discarded, they get
    // interpreted as + opcodes which are very different.
    {
        "ECDHE-RSA-AES128-GCM-SHA256:"
        "ECDHE-RSA-AES256-GCM-SHA384:"
        "@STRENGTH+AES256",
        {
            {TLS1_CK_ECDHE_RSA_WITH_AES_256_GCM_SHA384, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    {
        "ECDHE-RSA-AES128-GCM-SHA256:"
        "ECDHE-RSA-AES256-GCM-SHA384:"
        "@STRENGTH+AES256:"
        "ECDHE-RSA-CHACHA20-POLY1305",
        {
            {TLS1_CK_ECDHE_RSA_WITH_AES_256_GCM_SHA384, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, 0},
        },
        false,
    },
    // Exact ciphers may not be used in multi-part rules; they are treated
    // as unknown aliases.
    {
        "ECDHE-ECDSA-AES128-GCM-SHA256:"
        "ECDHE-RSA-AES128-GCM-SHA256:"
        "!ECDHE-RSA-AES128-GCM-SHA256+RSA:"
        "!ECDSA+ECDHE-ECDSA-AES128-GCM-SHA256",
        {
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        true,
    },
    // SSLv3 matches everything that existed before TLS 1.2.
    {
        "AES128-SHA:AES128-SHA256:ECDHE-RSA-AES128-GCM-SHA256:!SSLv3",
        {
            {TLS1_CK_RSA_WITH_AES_128_SHA256, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // TLSv1.2 matches everything added in TLS 1.2.
    {
        "AES128-SHA:AES128-SHA256:ECDHE-RSA-AES128-GCM-SHA256:!TLSv1.2",
        {
            {TLS1_CK_RSA_WITH_AES_128_SHA, 0},
        },
        false,
    },
    // The two directives have no intersection.  But each component is valid, so
    // even in strict mode it is accepted.
    {
        "AES128-SHA:ECDHE-RSA-AES128-GCM-SHA256:!TLSv1.2+SSLv3",
        {
            {TLS1_CK_RSA_WITH_AES_128_SHA, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // Spaces, semi-colons and commas are separators.
    {
        "AES128-SHA: ECDHE-RSA-AES128-GCM-SHA256 AES256-SHA "
        ",ECDHE-ECDSA-AES128-GCM-SHA256 ; AES128-GCM-SHA256",
        {
            {TLS1_CK_RSA_WITH_AES_128_SHA, 0},
            {TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_RSA_WITH_AES_256_SHA, 0},
            {TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, 0},
            {TLS1_CK_RSA_WITH_AES_128_GCM_SHA256, 0},
        },
        // …but not in strict mode.
        true,
    },
};

// In kTLSv13RuleOnly, |rule| of each CipherTest can only match TLSv1.3 ciphers.
// e.g. kTLSv13RuleOnly does not have rule "AESGCM+AES128", which can match
// some TLSv1.2 ciphers.
static const CipherTest kTLSv13RuleOnly[] = {
    // Selecting individual ciphers should work.
    {
        "TLS_AES_256_GCM_SHA384:"
        "TLS_CHACHA20_POLY1305_SHA256:"
        "TLS_AES_128_GCM_SHA256",
        {
            {TLS1_CK_AES_256_GCM_SHA384, 0},
            {TLS1_CK_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // + reorders selected ciphers to the end, keeping their relative order.
    {
        "TLS_AES_256_GCM_SHA384:"
        "TLS_CHACHA20_POLY1305_SHA256:"
        "TLS_AES_128_GCM_SHA256:"
        "+AES",
        {
            {TLS1_CK_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_AES_256_GCM_SHA384, 0},
            {TLS1_CK_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // ! banishes ciphers from future selections.
    {
        "!CHACHA20:"
        "TLS_AES_256_GCM_SHA384:"
        "TLS_CHACHA20_POLY1305_SHA256:"
        "TLS_AES_128_GCM_SHA256:"
        "TLS_CHACHA20_POLY1305_SHA256",
        {
            {TLS1_CK_AES_256_GCM_SHA384, 0},
            {TLS1_CK_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // Square brackets specify equi-preference groups.
    {
        "[TLS_AES_128_GCM_SHA256|TLS_AES_256_GCM_SHA384]:"
        "TLS_CHACHA20_POLY1305_SHA256",
        {
            {TLS1_CK_AES_128_GCM_SHA256, 1},
            {TLS1_CK_AES_256_GCM_SHA384, 0},
            {TLS1_CK_CHACHA20_POLY1305_SHA256, 0},
        },
        false,
    },
    // Spaces, semi-colons and commas are separators.
    {
        "TLS_AES_256_GCM_SHA384 ; "
        "TLS_CHACHA20_POLY1305_SHA256 , "
        "TLS_AES_128_GCM_SHA256",
        {
            {TLS1_CK_AES_256_GCM_SHA384, 0},
            {TLS1_CK_CHACHA20_POLY1305_SHA256, 0},
            {TLS1_CK_AES_128_GCM_SHA256, 0},
        },
        false,
    },
};

// Besides kTLSv13RuleOnly, additional rules can match TLSv1.3 ciphers.
static const CipherTest kTLSv13CipherTests[] = {
    // Multiple masks can be ANDed in a single rule.
    {
        "AESGCM+AES128",
        {
            {TLS1_CK_AES_128_GCM_SHA256, 0},
        },
        false,
    },
    // - removes selected ciphers, but preserves their order for future
    // selections. Select AES_128_GCM, but order the key exchanges RSA,
    // ECDHE_RSA.
    {
        "ALL:-AES",
        {
            {TLS1_CK_CHACHA20_POLY1305_SHA256, 0},
        },
        false,
    },
    // Unknown selectors or TLSv1.2 ciphers are no-ops.
    {
        "TLS_CHACHA20_POLY1305_SHA256:"
        "ECDHE-RSA-CHACHA20-POLY1305:"
        "BOGUS1",
        {
            {TLS1_CK_CHACHA20_POLY1305_SHA256, 0},
        },
        true,
    },
};

static const char *kBadRules[] = {
    // Invalid brackets.
    "[ECDHE-RSA-CHACHA20-POLY1305|ECDHE-RSA-AES128-GCM-SHA256",
    "RSA]",
    "[[RSA]]",
    // Operators inside brackets.
    "[+RSA]",
    // Unknown directive.
    "@BOGUS",
    "BOGUS",
    // COMPLEMENTOFDEFAULT is empty.
    "COMPLEMENTOFDEFAULT",
    // Invalid command.
    "?BAR",
    // Special operators are not allowed if equi-preference groups are used.
    "[ECDHE-RSA-CHACHA20-POLY1305|ECDHE-RSA-AES128-GCM-SHA256]:+FOO",
    "[ECDHE-RSA-CHACHA20-POLY1305|ECDHE-RSA-AES128-GCM-SHA256]:!FOO",
    "[ECDHE-RSA-CHACHA20-POLY1305|ECDHE-RSA-AES128-GCM-SHA256]:-FOO",
    "[ECDHE-RSA-CHACHA20-POLY1305|ECDHE-RSA-AES128-GCM-SHA256]:@STRENGTH",
    // Opcode supplied, but missing selector.
    "+",
    // Spaces are forbidden in equal-preference groups.
    "[AES128-SHA | AES128-SHA256]",
};

static const char *kMustNotIncludeNull[] = {
    "ALL",  "DEFAULT", "HIGH",  "FIPS",  "SHA",
    "SHA1", "RSA",     "SSLv3", "TLSv1", "TLSv1.2",
};

static const char *kTLSv13MustNotIncludeNull[] = {
    "ALL",
    "DEFAULT",
    "HIGH",
    "FIPS",
};

static const char *kMustNotInclude3DES[] = {
    "ALL", "DEFAULT", "HIGH", "FIPS", "SSLv3", "TLSv1", "TLSv1.2",
};

static const CurveTest kCurveTests[] = {
    {
        "P-256",
        {SSL_GROUP_SECP256R1},
    },
    {
        "P-256:P-384:P-521:X25519",
        {
            SSL_GROUP_SECP256R1,
            SSL_GROUP_SECP384R1,
            SSL_GROUP_SECP521R1,
            SSL_GROUP_X25519,
        },
    },
    {
        "prime256v1:secp384r1:secp521r1:x25519",
        {
            SSL_GROUP_SECP256R1,
            SSL_GROUP_SECP384R1,
            SSL_GROUP_SECP521R1,
            SSL_GROUP_X25519,
        },
    },
    {
        "SecP256r1MLKEM768:prime256v1:secp384r1:secp521r1:x25519",
        {
            SSL_GROUP_SECP256R1_MLKEM768,
            SSL_GROUP_SECP256R1,
            SSL_GROUP_SECP384R1,
            SSL_GROUP_SECP521R1,
            SSL_GROUP_X25519,
        },
    },
    {
        "X25519MLKEM768:prime256v1:secp384r1",
        {
            SSL_GROUP_X25519_MLKEM768,
            SSL_GROUP_SECP256R1,
            SSL_GROUP_SECP384R1,
        },
    },
    {
        "X25519:X25519MLKEM768",
        {
            SSL_GROUP_X25519,
            SSL_GROUP_X25519_MLKEM768,
        },
    },
    {
        "X25519:SecP256r1MLKEM768:prime256v1",
        {
            SSL_GROUP_X25519,
            SSL_GROUP_SECP256R1_MLKEM768,
            SSL_GROUP_SECP256R1,
        },
    },
    {
        "SecP384r1MLKEM1024:X25519MLKEM768:SecP256r1MLKEM768",
        {
            SSL_GROUP_SECP384R1_MLKEM1024,
            SSL_GROUP_X25519_MLKEM768,
            SSL_GROUP_SECP256R1_MLKEM768,
        },
    },
    {
      "MLKEM512:MLKEM768:MLKEM1024",
      {
        SSL_GROUP_MLKEM512,
        SSL_GROUP_MLKEM768,
        SSL_GROUP_MLKEM1024,
      },
    },
    {
      "ML-KEM-512:ML-KEM-768:ML-KEM-1024",
      {
        SSL_GROUP_MLKEM512,
        SSL_GROUP_MLKEM768,
        SSL_GROUP_MLKEM1024,
      },
    },
};



static const char *kBadCurvesLists[] = {
    "",
    ":",
    "::",
    "P-256::X25519",
    "RSA:P-256",
    "P-256:RSA",
    "X25519:P-256:",
    ":X25519:P-256",
    "mlkem768",
    "x25519_mlkem768:prime256v1",
};

static STACK_OF(SSL_CIPHER) *tls13_ciphers(const SSL_CTX *ctx) {
  return ctx->tls13_cipher_list->ciphers.get();
}

static std::string CipherListToString(SSL_CTX *ctx, bool tlsv13_ciphers) {
  bool in_group = false;
  std::string ret;
  const STACK_OF(SSL_CIPHER) *ciphers =
      tlsv13_ciphers ? tls13_ciphers(ctx) : SSL_CTX_get_ciphers(ctx);
  for (size_t i = 0; i < sk_SSL_CIPHER_num(ciphers); i++) {
    const SSL_CIPHER *cipher = sk_SSL_CIPHER_value(ciphers, i);
    if (!in_group && SSL_CTX_cipher_in_group(ctx, i)) {
      ret += "\t[\n";
      in_group = true;
    }
    ret += "\t";
    if (in_group) {
      ret += "  ";
    }
    ret += SSL_CIPHER_get_name(cipher);
    ret += "\n";
    if (in_group && !SSL_CTX_cipher_in_group(ctx, i)) {
      ret += "\t]\n";
      in_group = false;
    }
  }
  return ret;
}

static bool CipherListsEqual(SSL_CTX *ctx,
                             const std::vector<ExpectedCipher> &expected,
                             bool tlsv13_ciphers) {
  STACK_OF(SSL_CIPHER) *ciphers =
      tlsv13_ciphers ? tls13_ciphers(ctx) : SSL_CTX_get_ciphers(ctx);
  if (sk_SSL_CIPHER_num(ciphers) != expected.size()) {
    return false;
  }

  for (size_t i = 0; i < expected.size(); i++) {
    const SSL_CIPHER *cipher = sk_SSL_CIPHER_value(ciphers, i);
    if (expected[i].id != SSL_CIPHER_get_id(cipher) ||
        expected[i].in_group_flag != !!SSL_CTX_cipher_in_group(ctx, i)) {
      return false;
    }
  }

  return true;
}

TEST(SSLTest, CipherRules) {
  for (const CipherTest &t : kCipherTests) {
    SCOPED_TRACE(t.rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);

    // We configure default TLS 1.3 ciphersuites in |SSL_CTX| which pollute
    // |ctx->cipher_list|. Set it to an empty list so we can test TLS 1.2
    // configurations.
    ASSERT_TRUE(SSL_CTX_set_ciphersuites(ctx.get(), ""));

    // Test lax mode.
    ASSERT_TRUE(SSL_CTX_set_cipher_list(ctx.get(), t.rule));
    EXPECT_TRUE(
        CipherListsEqual(ctx.get(), t.expected, false /* not TLSv1.3 only */))
        << "Cipher rule evaluated to:\n"
        << CipherListToString(ctx.get(), false /* not TLSv1.3 only */);

    // Test strict mode.
    if (t.strict_fail) {
      EXPECT_FALSE(SSL_CTX_set_strict_cipher_list(ctx.get(), t.rule));
    } else {
      ASSERT_TRUE(SSL_CTX_set_strict_cipher_list(ctx.get(), t.rule));
      EXPECT_TRUE(
          CipherListsEqual(ctx.get(), t.expected, false /* not TLSv1.3 only */))
          << "Cipher rule evaluated to:\n"
          << CipherListToString(ctx.get(), false /* not TLSv1.3 only */);
    }
  }

  for (const char *rule : kBadRules) {
    SCOPED_TRACE(rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);

    EXPECT_FALSE(SSL_CTX_set_cipher_list(ctx.get(), rule));
    ERR_clear_error();
  }

  // kTLSv13RuleOnly are valid test cases for |SSL_CTX_set_ciphersuites|,
  // which configures only TLSv1.3 ciphers.
  // |SSL_CTX_set_cipher_list| only supports TLSv1.2 and below ciphers
  // configuration. Accordingly, kTLSv13RuleOnly result in
  // |SSL_R_NO_CIPHER_MATCH|.
  for (const CipherTest &t : kTLSv13RuleOnly) {
    SCOPED_TRACE(t.rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);

    // We configure default TLS 1.3 ciphersuites in |SSL_CTX| which pollute
    // |ctx->cipher_list|. Set it to an empty list so we can test TLS 1.2
    // configurations.
    ASSERT_TRUE(SSL_CTX_set_ciphersuites(ctx.get(), ""));

    EXPECT_FALSE(SSL_CTX_set_cipher_list(ctx.get(), t.rule));
    ASSERT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_CIPHER_MATCH);
    ERR_clear_error();
  }

  for (const char *rule : kMustNotIncludeNull) {
    SCOPED_TRACE(rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);

    ASSERT_TRUE(SSL_CTX_set_strict_cipher_list(ctx.get(), rule));
    for (const SSL_CIPHER *cipher : SSL_CTX_get_ciphers(ctx.get())) {
      EXPECT_NE(NID_undef, SSL_CIPHER_get_cipher_nid(cipher));
    }
  }

  for (const char *rule : kMustNotInclude3DES) {
    SCOPED_TRACE(rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);

    ASSERT_TRUE(SSL_CTX_set_strict_cipher_list(ctx.get(), rule));
    for (const SSL_CIPHER *cipher : SSL_CTX_get_ciphers(ctx.get())) {
      EXPECT_NE(NID_des_ede3_cbc, SSL_CIPHER_get_cipher_nid(cipher));
    }
  }
}

static std::vector<CipherTest> combine_tests(const CipherTest *c1,
                                             size_t size_1,
                                             const CipherTest *c2,
                                             size_t size_2) {
  std::vector<CipherTest> ret(size_1 + size_2);
  size_t j = 0;
  for (size_t i = 0; i < size_1; i++) {
    ret[j++] = c1[i];
  }
  for (size_t i = 0; i < size_2; i++) {
    ret[j++] = c2[i];
  }
  return ret;
}

TEST(SSLTest, TLSv13CipherRules) {
  std::vector<CipherTest> cipherRules =
      combine_tests(kTLSv13RuleOnly, OPENSSL_ARRAY_SIZE(kTLSv13RuleOnly),
                    kTLSv13CipherTests, OPENSSL_ARRAY_SIZE(kTLSv13CipherTests));
  for (const CipherTest &t : cipherRules) {
    SCOPED_TRACE(t.rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);
    bssl::UniquePtr<SSL> ssl(SSL_new(ctx.get()));
    ASSERT_TRUE(ssl);

    // Test lax mode.
    ASSERT_TRUE(SSL_CTX_set_ciphersuites(ctx.get(), t.rule));
    ASSERT_TRUE(SSL_set_ciphersuites(ssl.get(), t.rule));
    EXPECT_TRUE(
        CipherListsEqual(ctx.get(), t.expected, true /* TLSv1.3 only */))
        << "Cipher rule evaluated to:\n"
        << CipherListToString(ctx.get(), true /* TLSv1.3 only */);

    // TODO: add |SSL_CTX_set_strict_ciphersuites| and test strict mode.
  }

  for (const char *rule : kBadRules) {
    SCOPED_TRACE(rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);
    bssl::UniquePtr<SSL> ssl(SSL_new(ctx.get()));
    ASSERT_TRUE(ssl);

    EXPECT_FALSE(SSL_CTX_set_ciphersuites(ctx.get(), rule));
    EXPECT_FALSE(SSL_set_ciphersuites(ssl.get(), rule));
    ERR_clear_error();
  }

  for (const char *rule : kTLSv13MustNotIncludeNull) {
    SCOPED_TRACE(rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);
    bssl::UniquePtr<SSL> ssl(SSL_new(ctx.get()));
    ASSERT_TRUE(ssl);

    ASSERT_TRUE(SSL_CTX_set_ciphersuites(ctx.get(), rule));
    ASSERT_TRUE(SSL_set_ciphersuites(ssl.get(), rule));
    // Currenly, only three TLSv1.3 ciphers are supported.
    EXPECT_EQ(3u, sk_SSL_CIPHER_num(tls13_ciphers(ctx.get())));
    for (const SSL_CIPHER *cipher : tls13_ciphers(ctx.get())) {
      EXPECT_NE(NID_undef, SSL_CIPHER_get_cipher_nid(cipher));
    }
  }

  // kCipherTests are valid test cases for |SSL_CTX_set_cipher_list|,
  // which configures only TLSv1.2 and below ciphers.
  // |SSL_CTX_set_ciphersuites| only supports TLSv1.3 ciphers configuration.
  // Accordingly, kCipherTests result in |SSL_R_NO_CIPHER_MATCH|.
  // If kCipherTests starts to include rules that can match TLSv1.3 ciphers,
  // kCipherTests should get splitted.
  for (const CipherTest &t : kCipherTests) {
    SCOPED_TRACE(t.rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);
    bssl::UniquePtr<SSL> ssl(SSL_new(ctx.get()));
    ASSERT_TRUE(ssl);

    EXPECT_FALSE(SSL_CTX_set_ciphersuites(ctx.get(), t.rule));
    EXPECT_FALSE(SSL_set_ciphersuites(ssl.get(), t.rule));
    ASSERT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_CIPHER_MATCH);
    ERR_clear_error();
  }
}

// Exercise both setters on both endpoints.
class TLS13CipherSuitesTest
    : public testing::TestWithParam<std::tuple<bool, bool>> {
 protected:
  bool UseContext() const { return std::get<0>(GetParam()); }
  bool IsServer() const { return std::get<1>(GetParam()); }

  void SetUp() override {
    client_ctx_.reset(SSL_CTX_new(TLS_method()));
    server_ctx_ = CreateContextWithTestCertificate(TLS_method());
    ASSERT_TRUE(client_ctx_);
    ASSERT_TRUE(server_ctx_);
    for (SSL_CTX *ctx : {client_ctx_.get(), server_ctx_.get()}) {
      ASSERT_TRUE(SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION));
      ASSERT_TRUE(SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION));
    }
    // |SSL_new| copies the protocol versions, so configure the contexts first.
    if (!UseContext()) {
      ASSERT_TRUE(CreateClientAndServer(&client_, &server_, client_ctx_.get(),
                                        server_ctx_.get()));
    }
  }

  SSL_CTX *Context() const {
    return IsServer() ? server_ctx_.get() : client_ctx_.get();
  }
  SSL *Connection() const { return IsServer() ? server_.get() : client_.get(); }
  int SetCipherSuites(const char *rule) {
    return UseContext() ? SSL_CTX_set_ciphersuites(Context(), rule)
                        : SSL_set_ciphersuites(Connection(), rule);
  }
  int SetCipherList(const char *rule) {
    return UseContext() ? SSL_CTX_set_cipher_list(Context(), rule)
                        : SSL_set_cipher_list(Connection(), rule);
  }
  int SetStrictCipherList(const char *rule) {
    return UseContext() ? SSL_CTX_set_strict_cipher_list(Context(), rule)
                        : SSL_set_strict_cipher_list(Connection(), rule);
  }

  static std::vector<uint32_t> CipherIDs(const STACK_OF(SSL_CIPHER) *ciphers,
                                         bool tls13_only = false) {
    std::vector<uint32_t> ids;
    for (const SSL_CIPHER *cipher : ciphers) {
      if (!tls13_only || SSL_CIPHER_get_min_version(cipher) == TLS1_3_VERSION) {
        ids.push_back(SSL_CIPHER_get_id(cipher));
      }
    }
    return ids;
  }
  std::vector<uint32_t> CipherIDs(bool tls13_only = false) const {
    return CipherIDs(UseContext() ? SSL_CTX_get_ciphers(Context())
                                  : SSL_get_ciphers(Connection()),
                     tls13_only);
  }

  // TLS13List returns the endpoint's internal TLS 1.3 list, falling back to the
  // context's as the handshake does. The public getters only expose the
  // combined list, so check this one directly to catch a setter that updates
  // one list but not the other.
  const STACK_OF(SSL_CIPHER) *TLS13List() const {
    if (UseContext()) {
      return Context()->tls13_cipher_list->ciphers.get();
    }
    const SSL *ssl = Connection();
    return (ssl->config->tls13_cipher_list ? ssl->config->tls13_cipher_list
                                           : ssl->ctx->tls13_cipher_list)
        ->ciphers.get();
  }

  void ExpectNoMatch() {
    // A TLS 1.2 suite and an unknown name both match no TLS 1.3 suites.
    for (const char *rule : {"ECDHE-RSA-AES128-GCM-SHA256", "BOGUS"}) {
      SCOPED_TRACE(rule);
      const auto before = CipherIDs();
      const auto before_tls13 = CipherIDs(TLS13List());
      EXPECT_EQ(0, SetCipherSuites(rule));
      const uint32_t err = ERR_get_error();
      EXPECT_EQ(ERR_LIB_SSL, ERR_GET_LIB(err));
      EXPECT_EQ(SSL_R_NO_CIPHER_MATCH, ERR_GET_REASON(err));
      ERR_clear_error();
      // Compare the entire combined list, including its order and legacy
      // suites, as well as the TLS 1.3 list itself.
      EXPECT_EQ(before, CipherIDs());
      EXPECT_EQ(before_tls13, CipherIDs(TLS13List()));
    }
  }

  void CheckHandshake(const char *peer_suite, bool should_succeed) {
    const auto expected = CipherIDs();
    if (UseContext()) {
      SSL_CTX *peer = IsServer() ? client_ctx_.get() : server_ctx_.get();
      ASSERT_EQ(1, SSL_CTX_set_ciphersuites(peer, peer_suite));
      ASSERT_TRUE(CreateClientAndServer(&client_, &server_, client_ctx_.get(),
                                        server_ctx_.get()));
    } else {
      SSL *peer = IsServer() ? client_.get() : server_.get();
      ASSERT_EQ(1, SSL_set_ciphersuites(peer, peer_suite));
    }
    EXPECT_EQ(expected, CipherIDs(SSL_get_ciphers(Connection())));
    SSL_set_shed_handshake_config(client_.get(), 0);
    SSL_set_shed_handshake_config(server_.get(), 0);
    ASSERT_EQ(0u, ERR_peek_error());
    const bool connected = CompleteHandshakes(client_.get(), server_.get());
    EXPECT_EQ(should_succeed, connected);
    if (connected) {
      for (SSL *ssl : {client_.get(), server_.get()}) {
        EXPECT_EQ(TLS1_3_VERSION, SSL_version(ssl));
        EXPECT_STREQ(peer_suite,
                     SSL_CIPHER_standard_name(SSL_get_current_cipher(ssl)));
      }
    } else if (!should_succeed) {
      const uint32_t err = ERR_get_error();
      EXPECT_EQ(ERR_LIB_SSL, ERR_GET_LIB(err));
      EXPECT_EQ(SSL_R_NO_SHARED_CIPHER, ERR_GET_REASON(err));
    }
    ERR_clear_error();
    EXPECT_EQ(expected, CipherIDs(SSL_get_ciphers(Connection())));
  }

 private:
  UniquePtr<SSL_CTX> client_ctx_, server_ctx_;
  UniquePtr<SSL> client_, server_;
};

INSTANTIATE_TEST_SUITE_P(Setters, TLS13CipherSuitesTest,
                         testing::Combine(testing::Bool(), testing::Bool()));

TEST_P(TLS13CipherSuitesTest, NoMatchPreservesDefaults) {
  ASSERT_FALSE(CipherIDs(true).empty());
  ExpectNoMatch();
  CheckHandshake("TLS_AES_128_GCM_SHA256", true);
}

TEST_P(TLS13CipherSuitesTest, NoMatchPreservesCustomPolicy) {
  ASSERT_EQ(1, SetCipherSuites("TLS_AES_256_GCM_SHA384"));
  EXPECT_EQ((std::vector<uint32_t>{TLS1_3_CK_AES_256_GCM_SHA384}),
            CipherIDs(true));
  ExpectNoMatch();
  CheckHandshake("TLS_AES_256_GCM_SHA384", true);
}

TEST_P(TLS13CipherSuitesTest, NoMatchPreservesOrder) {
  ASSERT_EQ(1,
            SetCipherSuites("TLS_AES_256_GCM_SHA384:TLS_AES_128_GCM_SHA256"));
  EXPECT_EQ((std::vector<uint32_t>{TLS1_3_CK_AES_256_GCM_SHA384,
                                   TLS1_3_CK_AES_128_GCM_SHA256}),
            CipherIDs(true));
  ExpectNoMatch();
  CheckHandshake("TLS_AES_256_GCM_SHA384", true);
}

TEST_P(TLS13CipherSuitesTest, NoMatchRejectsExcludedSuite) {
  ASSERT_EQ(1, SetCipherSuites("TLS_AES_256_GCM_SHA384"));
  ExpectNoMatch();
  CheckHandshake("TLS_AES_128_GCM_SHA256", false);
}

TEST_P(TLS13CipherSuitesTest, LegacyOnlyDualSetter) {
  auto expected = CipherIDs(true);
  ASSERT_FALSE(expected.empty());
  ASSERT_EQ(1, SetCipherList("ECDHE-RSA-AES128-GCM-SHA256"));
  expected.push_back(TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256);
  EXPECT_EQ(expected, CipherIDs());
  ExpectNoMatch();
  CheckHandshake("TLS_AES_128_GCM_SHA256", true);
}

TEST_P(TLS13CipherSuitesTest, DefaultAliases) {
  const auto defaults = CipherIDs();
  for (const char *rule : {"DEFAULT", "ALL"}) {
    SCOPED_TRACE(rule);
    ASSERT_EQ(1, SetCipherSuites(""));
    ASSERT_EQ(1, SetCipherSuites(rule));
    EXPECT_EQ(defaults, CipherIDs());
  }
  CheckHandshake("TLS_AES_128_GCM_SHA256", true);
}

// Unlike OpenSSL, the non-strict legacy setters succeed for an empty string.
// They clear only the legacy suites, without broadening the TLS 1.3 policy.
TEST_P(TLS13CipherSuitesTest, LegacyEmptyKeepsTLS13Suites) {
  for (const char *policy : {"DEFAULT", "TLS_AES_256_GCM_SHA384", ""}) {
    SCOPED_TRACE(*policy == '\0' ? "empty TLS 1.3 policy" : policy);
    ASSERT_EQ(1, SetCipherSuites(policy));
    const auto tls13 = CipherIDs(TLS13List());
    ASSERT_EQ(1, SetCipherList("ECDHE-RSA-AES128-GCM-SHA256"));
    ASSERT_EQ(0u, ERR_peek_error());
    EXPECT_EQ(1, SetCipherList(""));
    EXPECT_EQ(0u, ERR_peek_error());
    EXPECT_EQ(tls13, CipherIDs());
    EXPECT_EQ(tls13, CipherIDs(TLS13List()));
  }
}

// A successfully parsed legacy rule that matches nothing fails (except an
// empty string in non-strict mode), clearing only the legacy suites.
TEST_P(TLS13CipherSuitesTest, LegacyNoMatchKeepsTLS13Suites) {
  struct Case {
    bool strict;
    const char *rule;
  };
  // A TLS 1.3 suite name matches nothing in a legacy rule.
  const Case kCases[] = {{false, "BOGUS"},
                         {false, "TLS_AES_128_GCM_SHA256"},
                         {true, ""},
                         {true, "ALL:!ALL"}};
  for (const char *policy : {"DEFAULT", "TLS_AES_256_GCM_SHA384", ""}) {
    SCOPED_TRACE(*policy == '\0' ? "empty TLS 1.3 policy" : policy);
    ASSERT_EQ(1, SetCipherSuites(policy));
    const auto tls13 = CipherIDs(TLS13List());
    for (const Case &c : kCases) {
      SCOPED_TRACE(std::string(c.strict ? "strict " : "lax ") + c.rule);
      ASSERT_EQ(1, SetCipherList("ECDHE-RSA-AES128-GCM-SHA256"));
      ASSERT_EQ(0u, ERR_peek_error());
      EXPECT_EQ(0,
                c.strict ? SetStrictCipherList(c.rule) : SetCipherList(c.rule));
      const uint32_t err = ERR_get_error();
      EXPECT_EQ(ERR_LIB_SSL, ERR_GET_LIB(err));
      EXPECT_EQ(SSL_R_NO_CIPHER_MATCH, ERR_GET_REASON(err));
      ERR_clear_error();
      // Only the TLS 1.3 suites remain, in both the combined and internal
      // lists.
      EXPECT_EQ(tls13, CipherIDs());
      EXPECT_EQ(tls13, CipherIDs(TLS13List()));
    }
  }
}

// A client rejects a server-chosen suite missing from its combined list.
TEST_P(TLS13CipherSuitesTest, LegacyNoMatchStillHandshakes) {
  EXPECT_EQ(0, SetCipherList("TLS_AES_128_GCM_SHA256"));
  ERR_clear_error();
  CheckHandshake("TLS_AES_128_GCM_SHA256", true);
}

// A rule rejected before it produces any list changes nothing.
TEST_P(TLS13CipherSuitesTest, LegacyInvalidRuleLeavesConfigUnchanged) {
  ASSERT_EQ(1, SetCipherList("ECDHE-RSA-AES128-GCM-SHA256"));
  const auto before = CipherIDs();
  const auto before_tls13 = CipherIDs(TLS13List());
  EXPECT_EQ(0, SetStrictCipherList("ECDHE-RSA-AES128-GCM-SHA256:BOGUS"));
  ERR_clear_error();
  EXPECT_EQ(before, CipherIDs());
  EXPECT_EQ(before_tls13, CipherIDs(TLS13List()));
  CheckHandshake("TLS_AES_128_GCM_SHA256", true);
}

// An empty TLS 1.3 list on the server, whether set on its |SSL_CTX| or on its
// |SSL|, allows no TLS 1.3 cipher suites. The server does not fall back to TLS
// 1.2, but clients that only support TLS 1.2 can still connect.
TEST(SSLTest, EmptyTLS13CipherList) {
  for (bool on_ssl : {false, true}) {
    for (uint16_t client_max : {TLS1_3_VERSION, TLS1_2_VERSION}) {
      SCOPED_TRACE(testing::Message()
                   << (on_ssl ? "SSL" : "SSL_CTX") << " " << client_max);
      bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
      bssl::UniquePtr<SSL_CTX> server_ctx =
          CreateContextWithTestCertificate(TLS_method());
      ASSERT_TRUE(client_ctx);
      ASSERT_TRUE(server_ctx);
      ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), client_max));
      if (!on_ssl) {
        ASSERT_TRUE(SSL_CTX_set_ciphersuites(server_ctx.get(), ""));
      }

      bssl::UniquePtr<SSL> client, server;
      ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                        server_ctx.get()));
      if (on_ssl) {
        ASSERT_TRUE(SSL_set_ciphersuites(server.get(), ""));
      }
      ERR_clear_error();
      if (client_max == TLS1_3_VERSION) {
        EXPECT_FALSE(CompleteHandshakes(client.get(), server.get()));
        EXPECT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);
      } else {
        ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
        EXPECT_EQ(SSL_version(server.get()), TLS1_2_VERSION);
      }
      ERR_clear_error();
    }
  }
}

TEST(SSLTest, CurveRules) {
  for (const CurveTest &t : kCurveTests) {
    SCOPED_TRACE(t.rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);

    ASSERT_TRUE(SSL_CTX_set1_groups_list(ctx.get(), t.rule));
    ASSERT_EQ(t.expected.size(), ctx->supported_group_list.size());
    for (size_t i = 0; i < t.expected.size(); i++) {
      EXPECT_EQ(t.expected[i], ctx->supported_group_list[i]);
    }
  }

  for (const char *rule : kBadCurvesLists) {
    SCOPED_TRACE(rule);
    bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(TLS_method()));
    ASSERT_TRUE(ctx);

    EXPECT_FALSE(SSL_CTX_set1_groups_list(ctx.get(), rule));
    ERR_clear_error();
  }
}



static void ExpectDefaultVersion(uint16_t min_version, uint16_t max_version,
                                 const SSL_METHOD *(*method)(void)) {
  bssl::UniquePtr<SSL_CTX> ctx(SSL_CTX_new(method()));
  ASSERT_TRUE(ctx);
  bssl::UniquePtr<SSL> ssl(SSL_new(ctx.get()));
  ASSERT_TRUE(ssl);
  EXPECT_EQ(0, SSL_CTX_get_min_proto_version(ctx.get()));
  EXPECT_EQ(0, SSL_CTX_get_max_proto_version(ctx.get()));
  EXPECT_EQ(0, SSL_get_min_proto_version(ssl.get()));
  EXPECT_EQ(0, SSL_get_max_proto_version(ssl.get()));

  EXPECT_TRUE(SSL_CTX_set_min_proto_version(ctx.get(), min_version));
  EXPECT_TRUE(SSL_CTX_set_max_proto_version(ctx.get(), max_version));
  EXPECT_EQ(min_version, SSL_CTX_get_min_proto_version(ctx.get()));
  EXPECT_EQ(max_version, SSL_CTX_get_max_proto_version(ctx.get()));
  EXPECT_TRUE(SSL_set_min_proto_version(ssl.get(), min_version));
  EXPECT_TRUE(SSL_set_max_proto_version(ssl.get(), max_version));
  EXPECT_EQ(min_version, SSL_get_min_proto_version(ssl.get()));
  EXPECT_EQ(max_version, SSL_get_max_proto_version(ssl.get()));
}

TEST(SSLTest, DefaultVersion) {
  ExpectDefaultVersion(TLS1_VERSION, TLS1_3_VERSION, &TLS_method);
  ExpectDefaultVersion(TLS1_VERSION, TLS1_VERSION, &TLSv1_method);
  ExpectDefaultVersion(TLS1_1_VERSION, TLS1_1_VERSION, &TLSv1_1_method);
  ExpectDefaultVersion(TLS1_2_VERSION, TLS1_2_VERSION, &TLSv1_2_method);
  ExpectDefaultVersion(DTLS1_VERSION, DTLS1_2_VERSION, &DTLS_method);
  ExpectDefaultVersion(DTLS1_VERSION, DTLS1_VERSION, &DTLSv1_method);
  ExpectDefaultVersion(DTLS1_2_VERSION, DTLS1_2_VERSION, &DTLSv1_2_method);
}

TEST(SSLTest, CipherProperties) {
  static const struct {
    int id;
    const char *standard_name;
    int cipher_nid;
    int digest_nid;
    int kx_nid;
    int auth_nid;
    int prf_nid;
  } kTests[] = {
      {
          SSL3_CK_RSA_DES_192_CBC3_SHA,
          "TLS_RSA_WITH_3DES_EDE_CBC_SHA",
          NID_des_ede3_cbc,
          NID_sha1,
          NID_kx_rsa,
          NID_auth_rsa,
          NID_md5_sha1,
      },
      {
          TLS1_CK_RSA_WITH_AES_128_SHA,
          "TLS_RSA_WITH_AES_128_CBC_SHA",
          NID_aes_128_cbc,
          NID_sha1,
          NID_kx_rsa,
          NID_auth_rsa,
          NID_md5_sha1,
      },
      {
          TLS1_CK_RSA_WITH_AES_128_SHA256,
          "TLS_RSA_WITH_AES_128_CBC_SHA256",
          NID_aes_128_cbc,
          NID_sha256,
          NID_kx_rsa,
          NID_auth_rsa,
          NID_sha256,
      },
      {
          TLS1_CK_PSK_WITH_AES_256_CBC_SHA,
          "TLS_PSK_WITH_AES_256_CBC_SHA",
          NID_aes_256_cbc,
          NID_sha1,
          NID_kx_psk,
          NID_auth_psk,
          NID_md5_sha1,
      },
      {
          TLS1_CK_ECDHE_RSA_WITH_AES_128_CBC_SHA,
          "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA",
          NID_aes_128_cbc,
          NID_sha1,
          NID_kx_ecdhe,
          NID_auth_rsa,
          NID_md5_sha1,
      },
      {
          TLS1_CK_ECDHE_RSA_WITH_AES_128_SHA256,
          "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA256",
          NID_aes_128_cbc,
          NID_sha256,
          NID_kx_ecdhe,
          NID_auth_rsa,
          NID_sha256,
      },
      {
          TLS1_CK_ECDHE_RSA_WITH_AES_256_CBC_SHA,
          "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA",
          NID_aes_256_cbc,
          NID_sha1,
          NID_kx_ecdhe,
          NID_auth_rsa,
          NID_md5_sha1,
      },
      {
          TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
          "TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256",
          NID_aes_128_gcm,
          NID_undef,
          NID_kx_ecdhe,
          NID_auth_rsa,
          NID_sha256,
      },
      {
          TLS1_CK_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
          "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256",
          NID_aes_128_gcm,
          NID_undef,
          NID_kx_ecdhe,
          NID_auth_ecdsa,
          NID_sha256,
      },
      {
          TLS1_CK_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
          "TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384",
          NID_aes_256_gcm,
          NID_undef,
          NID_kx_ecdhe,
          NID_auth_ecdsa,
          NID_sha384,
      },
      {
          TLS1_CK_ECDHE_PSK_WITH_AES_128_CBC_SHA,
          "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA",
          NID_aes_128_cbc,
          NID_sha1,
          NID_kx_ecdhe,
          NID_auth_psk,
          NID_md5_sha1,
      },
      {
          TLS1_CK_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
          "TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256",
          NID_chacha20_poly1305,
          NID_undef,
          NID_kx_ecdhe,
          NID_auth_rsa,
          NID_sha256,
      },
      {
          TLS1_3_CK_AES_256_GCM_SHA384,
          "TLS_AES_256_GCM_SHA384",
          NID_aes_256_gcm,
          NID_undef,
          NID_kx_any,
          NID_auth_any,
          NID_sha384,
      },
      {
          TLS1_3_CK_AES_128_GCM_SHA256,
          "TLS_AES_128_GCM_SHA256",
          NID_aes_128_gcm,
          NID_undef,
          NID_kx_any,
          NID_auth_any,
          NID_sha256,
      },
      {
          TLS1_3_CK_CHACHA20_POLY1305_SHA256,
          "TLS_CHACHA20_POLY1305_SHA256",
          NID_chacha20_poly1305,
          NID_undef,
          NID_kx_any,
          NID_auth_any,
          NID_sha256,
      },
  };

  for (const auto &t : kTests) {
    SCOPED_TRACE(t.standard_name);

    const SSL_CIPHER *cipher = SSL_get_cipher_by_value(t.id & 0xffff);
    ASSERT_TRUE(cipher);
    EXPECT_STREQ(t.standard_name, SSL_CIPHER_standard_name(cipher));

    EXPECT_EQ(t.cipher_nid, SSL_CIPHER_get_cipher_nid(cipher));
    EXPECT_EQ(t.digest_nid, SSL_CIPHER_get_digest_nid(cipher));
    EXPECT_EQ(t.kx_nid, SSL_CIPHER_get_kx_nid(cipher));
    EXPECT_EQ(t.auth_nid, SSL_CIPHER_get_auth_nid(cipher));
    const EVP_MD *md = SSL_CIPHER_get_handshake_digest(cipher);
    ASSERT_TRUE(md);
    EXPECT_EQ(t.prf_nid, EVP_MD_nid(md));
    EXPECT_EQ(t.prf_nid, SSL_CIPHER_get_prf_nid(cipher));
  }
}

// Correct ID and name
#define TLS13_AES_128_GCM_SHA256_BYTES ((const unsigned char *)"\x13\x01")
#define TLS13_CHACHA20_POLY1305_SHA256_BYTES ((const unsigned char *)"\x13\x03")
// Invalid ID
#define TLS13_AES_256_GCM_SHA384_BYTES ((const unsigned char *)"\x13\x13")
TEST(SSLTest, FindingCipher) {
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);
  // Configure only TLS 1.3.
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_3_VERSION));

  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(ConnectClientAndServer(&client, &server, client_ctx.get(),
                                     server_ctx.get()));

  SCOPED_TRACE("TLS_AES_128_GCM_SHA256");
  const SSL_CIPHER *cipher1 =
      SSL_CIPHER_find(server.get(), TLS13_AES_128_GCM_SHA256_BYTES);
  ASSERT_TRUE(cipher1);
  EXPECT_STREQ("TLS_AES_128_GCM_SHA256", SSL_CIPHER_standard_name(cipher1));

  SCOPED_TRACE("TLS_CHACHA20_POLY1305_SHA256");
  const SSL_CIPHER *cipher2 =
      SSL_CIPHER_find(server.get(), TLS13_CHACHA20_POLY1305_SHA256_BYTES);
  ASSERT_TRUE(cipher2);
  EXPECT_STREQ("TLS_CHACHA20_POLY1305_SHA256",
               SSL_CIPHER_standard_name(cipher2));

  SCOPED_TRACE("TLS_AES_256_GCM_SHA384");
  const SSL_CIPHER *cipher3 =
      SSL_CIPHER_find(client.get(), TLS13_AES_256_GCM_SHA384_BYTES);
  ASSERT_FALSE(cipher3);
}

// An |SSL| uses its |SSL_CTX|'s cipher suites, including later changes to them,
// until it sets its own.
TEST(SSLTest, CheckSSLCipherInheritance) {
  // This configures SSL_CTX objects with default TLS 1.2 and 1.3 ciphersuites
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);

  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(server_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(server_ctx.get(), TLS1_3_VERSION));

  auto set_ctx_ciphers = [&](const char *tls13, const char *tls12) {
    for (SSL_CTX *ctx : {client_ctx.get(), server_ctx.get()}) {
      ASSERT_TRUE(SSL_CTX_set_ciphersuites(ctx, tls13));
      ASSERT_TRUE(SSL_CTX_set_cipher_list(ctx, tls12));
    }
  };
  auto expect_ciphers = [](SSL *ssl, uint32_t tls13_id, uint32_t tls12_id) {
    const STACK_OF(SSL_CIPHER) *ciphers = SSL_get_ciphers(ssl);
    ASSERT_TRUE(ciphers);
    EXPECT_EQ(sk_SSL_CIPHER_num(ciphers), 2u);
    for (uint32_t id : {tls13_id, tls12_id}) {
      const SSL_CIPHER *cipher = SSL_get_cipher_by_value(id & 0xFFFF);
      ASSERT_TRUE(cipher);
      EXPECT_TRUE(sk_SSL_CIPHER_find_awslc(ciphers, nullptr, cipher));
    }
  };

  set_ctx_ciphers("TLS_AES_128_GCM_SHA256", "TLS_RSA_WITH_AES_128_CBC_SHA");
  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                    server_ctx.get()));

  // Changes to the |SSL_CTX| apply to an |SSL| without its own cipher suites.
  set_ctx_ciphers("TLS_AES_256_GCM_SHA384", "TLS_RSA_WITH_AES_256_CBC_SHA");
  for (SSL *ssl : {client.get(), server.get()}) {
    expect_ciphers(ssl, TLS1_3_CK_AES_256_GCM_SHA384,
                   TLS1_CK_RSA_WITH_AES_256_SHA);
  }

  // Once an |SSL| sets its own, later changes to the |SSL_CTX| do not apply.
  // Setting only the TLS 1.2 and below suites also fixes the TLS 1.3 suites to
  // the |SSL_CTX|'s current ones.
  for (SSL *ssl : {client.get(), server.get()}) {
    ASSERT_TRUE(SSL_set_cipher_list(ssl, "TLS_RSA_WITH_AES_128_CBC_SHA"));
  }
  set_ctx_ciphers("TLS_CHACHA20_POLY1305_SHA256",
                  "ECDHE-RSA-AES128-GCM-SHA256");
  for (SSL *ssl : {client.get(), server.get()}) {
    expect_ciphers(ssl, TLS1_3_CK_AES_256_GCM_SHA384,
                   TLS1_CK_RSA_WITH_AES_128_SHA);
  }
  for (SSL *ssl : {client.get(), server.get()}) {
    ASSERT_TRUE(SSL_set_ciphersuites(ssl, "TLS_AES_128_GCM_SHA256"));
  }
  set_ctx_ciphers("TLS_AES_256_GCM_SHA384", "ECDHE-RSA-AES256-GCM-SHA384");
  for (SSL *ssl : {client.get(), server.get()}) {
    expect_ciphers(ssl, TLS1_3_CK_AES_128_GCM_SHA256,
                   TLS1_CK_RSA_WITH_AES_128_SHA);
  }

  SSL_set_shed_handshake_config(client.get(), 1);
  SSL_set_shed_handshake_config(server.get(), 1);
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(server.get())),
            static_cast<uint32_t>(TLS1_3_CK_AES_128_GCM_SHA256));

  // Once the configuration is shed, the |SSL_CTX|'s cipher suites are reported.
  for (SSL *ssl : {client.get(), server.get()}) {
    expect_ciphers(ssl, TLS1_3_CK_AES_256_GCM_SHA384,
                   TLS1_CK_ECDHE_RSA_WITH_AES_256_GCM_SHA384);
  }
}

TEST(SSLTest, SSLGetCiphersReturnsTLS13Default) {
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);
  // Configure only TLS 1.3.
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(server_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(server_ctx.get(), TLS1_3_VERSION));

  bssl::UniquePtr<SSL> client, server;
  // Have to ensure config is not shed per current implementation of
  // SSL_get_ciphers.
  ASSERT_TRUE(ConnectClientAndServer(&client, &server, client_ctx.get(),
                                     server_ctx.get(), ClientConfig(), false));

  // Ensure default TLS 1.3 Ciphersuites are present
  const SSL_CIPHER *cipher1 =
      SSL_get_cipher_by_value(TLS1_3_CK_AES_128_GCM_SHA256 & 0xFFFF);
  ASSERT_TRUE(cipher1);
  const SSL_CIPHER *cipher2 =
      SSL_get_cipher_by_value(TLS1_3_CK_AES_256_GCM_SHA384 & 0xFFFF);
  ASSERT_TRUE(cipher2);
  const SSL_CIPHER *cipher3 =
      SSL_get_cipher_by_value(TLS1_3_CK_CHACHA20_POLY1305_SHA256 & 0xFFFF);
  ASSERT_TRUE(cipher3);

  STACK_OF(SSL_CIPHER) *client_ciphers = SSL_get_ciphers(client.get());
  STACK_OF(SSL_CIPHER) *server_ciphers = SSL_get_ciphers(server.get());

  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(client_ciphers, NULL, cipher1));
  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(client_ciphers, NULL, cipher2));
  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(client_ciphers, NULL, cipher3));

  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(server_ciphers, NULL, cipher1));
  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(server_ciphers, NULL, cipher2));
  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(server_ciphers, NULL, cipher3));
}

TEST(SSLTest, TLS13ConfigCiphers) {
  // This configures SSL_CTX objects with default TLS 1.2 and 1.3 ciphersuites
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);

  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(server_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(server_ctx.get(), TLS1_3_VERSION));

  // Restrict TLS 1.3 ciphersuite
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(
      client_ctx.get(), "TLS_AES_128_GCM_SHA256:TLS_AES_256_GCM_SHA384"));
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(
      server_ctx.get(), "TLS_AES_128_GCM_SHA256:TLS_AES_256_GCM_SHA384"));

  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                    server_ctx.get()));

  // Modify ciphersuites on the SSL object, this modifies ssl->config
  ASSERT_TRUE(SSL_set_ciphersuites(client.get(), "TLS_AES_256_GCM_SHA384"));
  ASSERT_TRUE(SSL_set_ciphersuites(server.get(), "TLS_AES_128_GCM_SHA256"));

  // Handshake should fail as config objects have no shared cipher.
  ASSERT_FALSE(CompleteHandshakes(client.get(), server.get()));
  ASSERT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);

  bssl::UniquePtr<SSL> client2, server2;
  ASSERT_TRUE(CreateClientAndServer(&client2, &server2, client_ctx.get(),
                                    server_ctx.get()));

  // Modify ciphersuites on the SSL object, this modifies ssl->config
  ASSERT_TRUE(
      SSL_set_ciphersuites(client2.get(), "TLS_CHACHA20_POLY1305_SHA256"));
  ASSERT_TRUE(
      SSL_set_ciphersuites(server2.get(), "TLS_CHACHA20_POLY1305_SHA256"));

  ASSERT_TRUE(CompleteHandshakes(client2.get(), server2.get()));
  ASSERT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(client2.get())),
            (uint32_t)TLS1_3_CK_CHACHA20_POLY1305_SHA256);
  ASSERT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(server2.get())),
            (uint32_t)TLS1_3_CK_CHACHA20_POLY1305_SHA256);
}

TEST(SSLTest, TLS13ConfigCtxInteraction) {
  // This configures SSL_CTX objects with default TLS 1.2 and 1.3 ciphersuites
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);

  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(server_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(server_ctx.get(), TLS1_3_VERSION));

  // Restrict TLS 1.3 ciphersuite on the SSL_CTX objects
  ASSERT_TRUE(
      SSL_CTX_set_ciphersuites(client_ctx.get(), "TLS_AES_128_GCM_SHA256"));
  ASSERT_TRUE(
      SSL_CTX_set_ciphersuites(server_ctx.get(), "TLS_AES_128_GCM_SHA256"));

  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                    server_ctx.get()));

  // Modify TLS 1.3 ciphersuites for client's SSL object, but not server
  ASSERT_TRUE(SSL_set_ciphersuites(client.get(), "TLS_AES_256_GCM_SHA384"));

  // Handshake should fail as client SSL config and server CTX objects have no
  // shared TLS 1.3 cipher.
  ASSERT_FALSE(CompleteHandshakes(client.get(), server.get()));
  ASSERT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);

  ERR_clear_error();

  bssl::UniquePtr<SSL> client2, server2;
  ASSERT_TRUE(CreateClientAndServer(&client2, &server2, client_ctx.get(),
                                    server_ctx.get()));

  // Modify TLS 1.3 ciphersuites for server2 SSL object, but not client
  ASSERT_TRUE(SSL_set_ciphersuites(server2.get(), "TLS_AES_256_GCM_SHA384"));

  // Handshake should fail as server SSL config and client CTX objects have no
  // shared TLS 1.3 cipher.
  ASSERT_FALSE(CompleteHandshakes(client2.get(), server2.get()));
  ASSERT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);
}

TEST(SSLTest, TLS12ConfigCiphers) {
  // This configures SSL_CTX objects with default TLS 1.2 and 1.3 ciphersuites
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);

  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(server_ctx.get(), TLS1_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(server_ctx.get(), TLS1_2_VERSION));

  // Restrict TLS 1.2 ciphersuite
  ASSERT_TRUE(SSL_CTX_set_cipher_list(
      client_ctx.get(),
      "TLS_RSA_WITH_AES_256_CBC_SHA:TLS_RSA_WITH_AES_256_GCM_SHA384"));
  ASSERT_TRUE(SSL_CTX_set_cipher_list(
      server_ctx.get(),
      "TLS_RSA_WITH_AES_256_CBC_SHA:TLS_RSA_WITH_AES_256_GCM_SHA384"));

  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                    server_ctx.get()));

  // Modify ciphersuites on the SSL object and introduce mismatch, this modifies
  // ssl->config
  ASSERT_TRUE(
      SSL_set_cipher_list(client.get(), "TLS_RSA_WITH_AES_256_CBC_SHA"));
  ASSERT_TRUE(
      SSL_set_cipher_list(server.get(), "TLS_RSA_WITH_AES_256_GCM_SHA384"));

  // Handshake should fail as config objects have no shared cipher.
  ASSERT_FALSE(CompleteHandshakes(client.get(), server.get()));
  ASSERT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);

  ERR_clear_error();

  bssl::UniquePtr<SSL> client2, server2;
  ASSERT_TRUE(CreateClientAndServer(&client2, &server2, client_ctx.get(),
                                    server_ctx.get()));

  // Modify ciphersuites on the SSL object with a new third cipher, this
  // modifies ssl->config
  ASSERT_TRUE(
      SSL_set_cipher_list(client2.get(), "TLS_RSA_WITH_AES_128_CBC_SHA"));
  ASSERT_TRUE(
      SSL_set_cipher_list(server2.get(), "TLS_RSA_WITH_AES_128_CBC_SHA"));

  ASSERT_TRUE(CompleteHandshakes(client2.get(), server2.get()));
  ASSERT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(client2.get())),
            (uint32_t)TLS1_CK_RSA_WITH_AES_128_SHA);
  ASSERT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(server2.get())),
            (uint32_t)TLS1_CK_RSA_WITH_AES_128_SHA);
}

TEST(SSLTest, TLS12ConfigCtxInteraction) {
  // This configures SSL_CTX objects with default TLS 1.2 and 1.3 ciphersuites
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);

  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(server_ctx.get(), TLS1_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(server_ctx.get(), TLS1_2_VERSION));

  // Restrict TLS 1.2 ciphersuites on the SSL_CTX objects
  ASSERT_TRUE(SSL_CTX_set_cipher_list(client_ctx.get(),
                                      "TLS_RSA_WITH_AES_256_CBC_SHA"));
  ASSERT_TRUE(SSL_CTX_set_cipher_list(server_ctx.get(),
                                      "TLS_RSA_WITH_AES_256_CBC_SHA"));

  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                    server_ctx.get()));

  // Modify TLS 1.2 ciphersuite for client's SSL object, but not server
  ASSERT_TRUE(
      SSL_set_cipher_list(client.get(), "TLS_RSA_WITH_AES_256_GCM_SHA384"));

  // Handshake should fail as client SSL config and server CTX objects have no
  // shared TLS 1.2 cipher.
  ASSERT_FALSE(CompleteHandshakes(client.get(), server.get()));
  ASSERT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);

  ERR_clear_error();

  bssl::UniquePtr<SSL> client2, server2;
  ASSERT_TRUE(CreateClientAndServer(&client2, &server2, client_ctx.get(),
                                    server_ctx.get()));

  // Modify TLS 1.2 ciphersuites for server2 SSL object, but not client
  ASSERT_TRUE(
      SSL_set_cipher_list(server2.get(), "TLS_RSA_WITH_AES_256_GCM_SHA384"));

  // Handshake should fail as server SSL config and client CTX objects have no
  // shared TLS 1.2 cipher.
  ASSERT_FALSE(CompleteHandshakes(client2.get(), server2.get()));
  ASSERT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);
}

// The following tests switch the server's |SSL_CTX| with |SSL_set_SSL_CTX|
// during the handshake, as servers do to select per-hostname configuration, and
// check which settings follow the switch.

// ContextSwitchCallback selects which of the server callbacks that run before
// cipher suite selection performs the switch.
enum class ContextSwitchCallback {
  kClientHello,
  kSelectCertificate,
  kServerName,
  kCertCb,
};

struct ContextSwitchParam {
  uint16_t version;
  ContextSwitchCallback callback;
  const char *name;
};

static const ContextSwitchParam kContextSwitchParams[] = {
    {TLS1_2_VERSION, ContextSwitchCallback::kClientHello, "TLS1_2_ClientHello"},
    {TLS1_2_VERSION, ContextSwitchCallback::kSelectCertificate,
     "TLS1_2_SelectCertificate"},
    {TLS1_2_VERSION, ContextSwitchCallback::kServerName, "TLS1_2_ServerName"},
    {TLS1_2_VERSION, ContextSwitchCallback::kCertCb, "TLS1_2_CertCb"},
    {TLS1_3_VERSION, ContextSwitchCallback::kClientHello, "TLS1_3_ClientHello"},
    {TLS1_3_VERSION, ContextSwitchCallback::kSelectCertificate,
     "TLS1_3_SelectCertificate"},
    {TLS1_3_VERSION, ContextSwitchCallback::kServerName, "TLS1_3_ServerName"},
    {TLS1_3_VERSION, ContextSwitchCallback::kCertCb, "TLS1_3_CertCb"},
};

// The initial context allows both suites of each pair below. The selected
// context only allows the first.
static const char kSwitchAllowedTLS12[] = "ECDHE-RSA-AES128-GCM-SHA256";
static const char kSwitchExcludedTLS12[] = "ECDHE-RSA-AES256-GCM-SHA384";
static const char kSwitchAllowedTLS13[] = "TLS_AES_128_GCM_SHA256";
static const char kSwitchExcludedTLS13[] = "TLS_AES_256_GCM_SHA384";

static std::string JoinCiphers(const char *first, const char *second) {
  return std::string(first) + ":" + second;
}

// ContextSwitchState configures |SwitchContextForTest|. It is attached to the
// server |SSL| with |SSL_set_app_data|.
struct ContextSwitchState {
  SSL_CTX *ctx = nullptr;
  // If not null, these are applied to the connection after switching to |ctx|.
  const char *cipher_list = nullptr;
  const char *ciphersuites = nullptr;
  const uint16_t *verify_prefs = nullptr;
  size_t num_verify_prefs = 0;
};

static bool SwitchContextForTest(SSL *ssl) {
  auto *state = static_cast<ContextSwitchState *>(SSL_get_app_data(ssl));
  if (state == nullptr || SSL_set_SSL_CTX(ssl, state->ctx) != state->ctx) {
    return false;
  }
  // Apply both cipher lists, in this order, to check that setting the TLS 1.3
  // list leaves the TLS 1.2 list in place.
  if (state->cipher_list != nullptr &&
      !SSL_set_cipher_list(ssl, state->cipher_list)) {
    return false;
  }
  if (state->ciphersuites != nullptr &&
      !SSL_set_ciphersuites(ssl, state->ciphersuites)) {
    return false;
  }
  if (state->verify_prefs != nullptr &&
      !SSL_set_verify_algorithm_prefs(ssl, state->verify_prefs,
                                      state->num_verify_prefs)) {
    return false;
  }
  return true;
}

class SSLContextSwitchTest : public testing::TestWithParam<ContextSwitchParam> {
 protected:
  void SetUp() override {
    client_ctx_.reset(SSL_CTX_new(TLS_method()));
    server_ctx_ = CreateContextWithTestCertificate(TLS_method());
    sni_ctx_.reset(SSL_CTX_new(TLS_method()));
    sni_cert_ = GetChainTestCertificate();
    bssl::UniquePtr<EVP_PKEY> sni_key = GetChainTestKey();
    ASSERT_TRUE(client_ctx_);
    ASSERT_TRUE(server_ctx_);
    ASSERT_TRUE(sni_ctx_);
    ASSERT_TRUE(sni_cert_);
    ASSERT_TRUE(sni_key);
    // Both server certificates are RSA, so the same suites work with either.
    ASSERT_TRUE(SSL_CTX_use_certificate(sni_ctx_.get(), sni_cert_.get()));
    ASSERT_TRUE(SSL_CTX_use_PrivateKey(sni_ctx_.get(), sni_key.get()));

    ASSERT_TRUE(SetBothSuites(server_ctx_.get()));
    ASSERT_TRUE(
        SSL_CTX_set_strict_cipher_list(sni_ctx_.get(), kSwitchAllowedTLS12));
    ASSERT_TRUE(SSL_CTX_set_ciphersuites(sni_ctx_.get(), kSwitchAllowedTLS13));

    ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx_.get(), version()));
    ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx_.get(), version()));

    state_.ctx = sni_ctx_.get();
    switch (GetParam().callback) {
      case ContextSwitchCallback::kClientHello:
        SSL_CTX_set_client_hello_cb(
            server_ctx_.get(),
            [](SSL *ssl, int *out_alert, void *arg) -> int {
              return SwitchContextForTest(ssl) ? SSL_CLIENT_HELLO_SUCCESS
                                               : SSL_CLIENT_HELLO_ERROR;
            },
            nullptr);
        break;
      case ContextSwitchCallback::kSelectCertificate:
        SSL_CTX_set_select_certificate_cb(
            server_ctx_.get(),
            [](const SSL_CLIENT_HELLO *client_hello)
                -> ssl_select_cert_result_t {
              return SwitchContextForTest(client_hello->ssl)
                         ? ssl_select_cert_success
                         : ssl_select_cert_error;
            });
        break;
      case ContextSwitchCallback::kServerName:
        SSL_CTX_set_tlsext_servername_callback(
            server_ctx_.get(), [](SSL *ssl, int *out_alert, void *arg) -> int {
              return SwitchContextForTest(ssl) ? SSL_TLSEXT_ERR_OK
                                               : SSL_TLSEXT_ERR_ALERT_FATAL;
            });
        break;
      case ContextSwitchCallback::kCertCb:
        SSL_CTX_set_cert_cb(
            server_ctx_.get(),
            [](SSL *ssl, void *arg) -> int {
              return SwitchContextForTest(ssl) ? 1 : 0;
            },
            nullptr);
        break;
    }
  }

  uint16_t version() const { return GetParam().version; }

  // SetBothSuites configures |ctx| to allow both suites of each pair.
  static bool SetBothSuites(SSL_CTX *ctx) {
    const std::string tls12 =
        JoinCiphers(kSwitchAllowedTLS12, kSwitchExcludedTLS12);
    const std::string tls13 =
        JoinCiphers(kSwitchAllowedTLS13, kSwitchExcludedTLS13);
    return SSL_CTX_set_strict_cipher_list(ctx, tls12.c_str()) &&
           SSL_CTX_set_ciphersuites(ctx, tls13.c_str());
  }

  uint32_t AllowedCipher() const {
    return version() == TLS1_3_VERSION
               ? TLS1_3_CK_AES_128_GCM_SHA256
               : TLS1_CK_ECDHE_RSA_WITH_AES_128_GCM_SHA256;
  }

  uint32_t ExcludedCipher() const {
    return version() == TLS1_3_VERSION
               ? TLS1_3_CK_AES_256_GCM_SHA384
               : TLS1_CK_ECDHE_RSA_WITH_AES_256_GCM_SHA384;
  }

  // ClientOffers configures the client to offer |tls12| or |tls13|, depending
  // on the version under test.
  bool ClientOffers(const char *tls12, const char *tls13) {
    return version() == TLS1_3_VERSION
               ? SSL_CTX_set_ciphersuites(client_ctx_.get(), tls13)
               : SSL_CTX_set_strict_cipher_list(client_ctx_.get(), tls12);
  }

  bool ClientOffersExcludedFirst() {
    return ClientOffers(
        JoinCiphers(kSwitchExcludedTLS12, kSwitchAllowedTLS12).c_str(),
        JoinCiphers(kSwitchExcludedTLS13, kSwitchAllowedTLS13).c_str());
  }

  // CreateConnection creates a client and server whose handshake has not yet
  // started. The server switches to |state_.ctx| during the handshake.
  bool CreateConnection(bssl::UniquePtr<SSL> *out_client,
                        bssl::UniquePtr<SSL> *out_server) {
    ERR_clear_error();
    return CreateClientAndServer(out_client, out_server, client_ctx_.get(),
                                 server_ctx_.get()) &&
           SSL_set_tlsext_host_name(out_client->get(), "sni.test") &&
           SSL_set_app_data(out_server->get(), &state_);
  }

  bssl::UniquePtr<SSL_CTX> client_ctx_, server_ctx_, sni_ctx_;
  bssl::UniquePtr<X509> sni_cert_;
  ContextSwitchState state_;
};

INSTANTIATE_TEST_SUITE_P(
    ContextSwitchTests, SSLContextSwitchTest,
    testing::ValuesIn(kContextSwitchParams),
    [](const testing::TestParamInfo<ContextSwitchParam> &info) {
      return std::string(info.param.name);
    });

// Switching contexts uses the new context's certificate and, as the connection
// has not set its own, its cipher suites.
TEST_P(SSLContextSwitchTest, UsesNewCipherSuites) {
  // A client that only offers a suite the new context excludes is rejected.
  ASSERT_TRUE(ClientOffers(kSwitchExcludedTLS12, kSwitchExcludedTLS13));
  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateConnection(&client, &server));
  EXPECT_FALSE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);
  EXPECT_EQ(SSL_get_SSL_CTX(server.get()), sni_ctx_.get());
  ERR_clear_error();

  // A client that prefers the excluded suite, but also offers the allowed one,
  // negotiates the allowed one.
  ASSERT_TRUE(ClientOffersExcludedFirst());
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(server.get())),
            AllowedCipher());
  bssl::UniquePtr<X509> peer(SSL_get_peer_certificate(client.get()));
  ASSERT_TRUE(peer);
  EXPECT_EQ(X509_cmp(peer.get(), sni_cert_.get()), 0);
}

// Cipher suites set on the connection before switching contexts are kept, so a
// suite that only those allow is still accepted.
TEST_P(SSLContextSwitchTest, KeepsConnectionCipherSuites) {
  ASSERT_TRUE(ClientOffers(kSwitchExcludedTLS12, kSwitchExcludedTLS13));
  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(SSL_set_strict_cipher_list(
      server.get(),
      JoinCiphers(kSwitchAllowedTLS12, kSwitchExcludedTLS12).c_str()));
  ASSERT_TRUE(SSL_set_ciphersuites(
      server.get(),
      JoinCiphers(kSwitchAllowedTLS13, kSwitchExcludedTLS13).c_str()));
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(SSL_get_SSL_CTX(server.get()), sni_ctx_.get());
  EXPECT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(server.get())),
            ExcludedCipher());
}

// Setting only the TLS 1.2 and below suites on the connection also fixes its
// TLS 1.3 suites to the initial context's, so neither follows the switch, and
// |SSL_get_ciphers| reports the suites the handshake used.
TEST_P(SSLContextSwitchTest, LegacySetterKeepsTLS13Suites) {
  ASSERT_TRUE(ClientOffers(kSwitchExcludedTLS12, kSwitchExcludedTLS13));
  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(SSL_set_strict_cipher_list(
      server.get(),
      JoinCiphers(kSwitchAllowedTLS12, kSwitchExcludedTLS12).c_str()));
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(SSL_get_SSL_CTX(server.get()), sni_ctx_.get());
  const SSL_CIPHER *cipher = SSL_get_current_cipher(server.get());
  EXPECT_EQ(SSL_CIPHER_get_id(cipher), ExcludedCipher());
  EXPECT_TRUE(
      sk_SSL_CIPHER_find_awslc(SSL_get_ciphers(server.get()), nullptr, cipher));
}

// Likewise, setting only the TLS 1.3 suites on the connection also fixes its
// TLS 1.2 and below suites to the initial context's.
TEST_P(SSLContextSwitchTest, TLS13SetterKeepsTLS12Suites) {
  ASSERT_TRUE(ClientOffers(kSwitchExcludedTLS12, kSwitchExcludedTLS13));
  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(SSL_set_ciphersuites(
      server.get(),
      JoinCiphers(kSwitchAllowedTLS13, kSwitchExcludedTLS13).c_str()));
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(SSL_get_SSL_CTX(server.get()), sni_ctx_.get());
  const SSL_CIPHER *cipher = SSL_get_current_cipher(server.get());
  EXPECT_EQ(SSL_CIPHER_get_id(cipher), ExcludedCipher());
  EXPECT_TRUE(
      sk_SSL_CIPHER_find_awslc(SSL_get_ciphers(server.get()), nullptr, cipher));
}

// An empty TLS 1.3 list set on the connection before the switch is kept, so TLS
// 1.3 handshakes fail even though the selected context allows some suites,
// while TLS 1.2 handshakes still succeed.
TEST_P(SSLContextSwitchTest, KeepsEmptyTLS13List) {
  ASSERT_TRUE(ClientOffers(kSwitchAllowedTLS12, kSwitchAllowedTLS13));
  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(SSL_set_ciphersuites(server.get(), ""));
  if (version() == TLS1_3_VERSION) {
    EXPECT_FALSE(CompleteHandshakes(client.get(), server.get()));
    EXPECT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);
    ERR_clear_error();
  } else {
    ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
    EXPECT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(server.get())),
              AllowedCipher());
  }
  EXPECT_EQ(SSL_get_SSL_CTX(server.get()), sni_ctx_.get());
}

// Cipher suites applied to the connection in the callback, after switching
// contexts, are used for the current handshake.
TEST_P(SSLContextSwitchTest, ApplyCipherSuites) {
  // Allow both suites in the selected context as well, so that only the lists
  // applied to the connection exclude one of them.
  ASSERT_TRUE(SetBothSuites(sni_ctx_.get()));
  state_.cipher_list = kSwitchAllowedTLS12;
  state_.ciphersuites = kSwitchAllowedTLS13;

  // A client that only offers a suite the applied lists exclude is rejected.
  ASSERT_TRUE(ClientOffers(kSwitchExcludedTLS12, kSwitchExcludedTLS13));
  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateConnection(&client, &server));
  EXPECT_FALSE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(ERR_GET_REASON(ERR_get_error()), SSL_R_NO_SHARED_CIPHER);
  EXPECT_EQ(SSL_get_SSL_CTX(server.get()), sni_ctx_.get());
  ERR_clear_error();

  ASSERT_TRUE(ClientOffersExcludedFirst());
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(SSL_CIPHER_get_id(SSL_get_current_cipher(server.get())),
            AllowedCipher());
}

// As in OpenSSL, switching contexts replaces both the signing and the
// peer-verification signature algorithm preferences, even if they were set on
// the connection.
TEST_P(SSLContextSwitchTest, SignatureAlgorithmPrefs) {
  static const uint16_t kInitialVerifyPrefs[] = {SSL_SIGN_RSA_PSS_RSAE_SHA256};
  static const uint16_t kConnectionVerifyPrefs[] = {
      SSL_SIGN_ECDSA_SECP384R1_SHA384};
  static const uint16_t kSNIVerifyPrefs[] = {SSL_SIGN_ECDSA_SECP256R1_SHA256};
  static const uint16_t kSNISigningPrefs[] = {SSL_SIGN_RSA_PSS_RSAE_SHA384};
  ASSERT_TRUE(SSL_CTX_set_verify_algorithm_prefs(
      server_ctx_.get(), kInitialVerifyPrefs,
      OPENSSL_ARRAY_SIZE(kInitialVerifyPrefs)));
  ASSERT_TRUE(SSL_CTX_set_verify_algorithm_prefs(
      sni_ctx_.get(), kSNIVerifyPrefs, OPENSSL_ARRAY_SIZE(kSNIVerifyPrefs)));
  ASSERT_TRUE(SSL_CTX_set_signing_algorithm_prefs(
      sni_ctx_.get(), kSNISigningPrefs, OPENSSL_ARRAY_SIZE(kSNISigningPrefs)));

  // Request, but do not require, a client certificate. This is configured on
  // the initial context because |SSL_new| copies the verify mode. The client
  // records the signature algorithms in the CertificateRequest.
  SSL_CTX_set_verify(server_ctx_.get(), SSL_VERIFY_PEER, nullptr);
  std::vector<uint16_t> requested;
  SSL_CTX_set_cert_cb(
      client_ctx_.get(),
      [](SSL *ssl, void *arg) -> int {
        const uint16_t *sigalgs = nullptr;
        size_t num_sigalgs = SSL_get0_peer_verify_algorithms(ssl, &sigalgs);
        static_cast<std::vector<uint16_t> *>(arg)->assign(
            sigalgs, sigalgs + num_sigalgs);
        return 1;
      },
      &requested);
  ASSERT_TRUE(ClientOffers(kSwitchAllowedTLS12, kSwitchAllowedTLS13));
  const std::vector<uint16_t> sni_verify(std::begin(kSNIVerifyPrefs),
                                         std::end(kSNIVerifyPrefs));

  // The server signs with, and requests, the new context's preferences.
  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(SSL_get_peer_signature_algorithm(client.get()),
            kSNISigningPrefs[0]);
  EXPECT_EQ(requested, sni_verify);

  // Preferences set on the connection before the switch are replaced.
  requested.clear();
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(SSL_set_verify_algorithm_prefs(
      server.get(), kConnectionVerifyPrefs,
      OPENSSL_ARRAY_SIZE(kConnectionVerifyPrefs)));
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(requested, sni_verify);

  // Preferences set on the connection after the switch are used.
  state_.verify_prefs = kConnectionVerifyPrefs;
  state_.num_verify_prefs = OPENSSL_ARRAY_SIZE(kConnectionVerifyPrefs);
  requested.clear();
  ASSERT_TRUE(CreateConnection(&client, &server));
  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  EXPECT_EQ(requested, std::vector<uint16_t>(std::begin(kConnectionVerifyPrefs),
                                             std::end(kConnectionVerifyPrefs)));
}

class TLS13ServerCipherPreferenceTest : public testing::Test {
 protected:
  static constexpr const char *kClientOrder =
      "TLS_AES_128_GCM_SHA256:TLS_AES_256_GCM_SHA384:"
      "TLS_CHACHA20_POLY1305_SHA256";
  static constexpr const char *kServerOrder =
      "TLS_AES_256_GCM_SHA384:TLS_AES_128_GCM_SHA256:"
      "TLS_CHACHA20_POLY1305_SHA256";

  void SetUp() override {
    client_ctx_.reset(SSL_CTX_new(TLS_method()));
    server_ctx_ = CreateContextWithTestCertificate(TLS_method());
    ASSERT_TRUE(client_ctx_);
    ASSERT_TRUE(server_ctx_);
    for (SSL_CTX *ctx : {client_ctx_.get(), server_ctx_.get()}) {
      ASSERT_TRUE(SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION));
      ASSERT_TRUE(SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION));
    }
    ASSERT_TRUE(SSL_CTX_set_ciphersuites(client_ctx_.get(), kClientOrder));
  }

  void CheckHandshake(SSL *client, SSL *server, uint32_t expected) {
    ASSERT_TRUE(CompleteHandshakes(client, server));
    for (SSL *ssl : {client, server}) {
      const SSL_CIPHER *cipher = SSL_get_current_cipher(ssl);
      ASSERT_TRUE(cipher);
      EXPECT_EQ(expected, SSL_CIPHER_get_id(cipher));
    }
  }

  void CheckHandshake(uint32_t expected) {
    UniquePtr<SSL> client, server;
    ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx_.get(),
                                      server_ctx_.get()));
    CheckHandshake(client.get(), server.get(), expected);
  }

  UniquePtr<SSL_CTX> client_ctx_, server_ctx_;
};

TEST_F(TLS13ServerCipherPreferenceTest, ExplicitOrder) {
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(server_ctx_.get(), kServerOrder));
  // The option on the client does not change the order it offers.
  SSL_CTX_set_options(client_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
  for (bool has_aes_hw : {false, true}) {
    SCOPED_TRACE(has_aes_hw);
    SSL_CTX_set_aes_hw_override_for_testing(server_ctx_.get(), has_aes_hw);
    SSL_CTX_clear_options(server_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
    CheckHandshake(has_aes_hw ? TLS1_3_CK_AES_128_GCM_SHA256
                              : TLS1_3_CK_CHACHA20_POLY1305_SHA256);
    SSL_CTX_set_options(server_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
    CheckHandshake(TLS1_3_CK_AES_256_GCM_SHA384);
  }
}

TEST_F(TLS13ServerCipherPreferenceTest, DefaultOrder) {
  SSL_CTX_set_options(server_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(client_ctx_.get(), kServerOrder));
  for (bool has_aes_hw : {false, true}) {
    SCOPED_TRACE(has_aes_hw);
    SSL_CTX_set_aes_hw_override_for_testing(server_ctx_.get(), has_aes_hw);
    const uint32_t expected = has_aes_hw ? TLS1_3_CK_AES_256_GCM_SHA384
                                         : TLS1_3_CK_CHACHA20_POLY1305_SHA256;
    CheckHandshake(expected);

    UniquePtr<SSL> client, server;
    ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx_.get(),
                                      server_ctx_.get()));
    // Taking a local copy of default suites is not explicit TLS 1.3 config.
    ASSERT_TRUE(
        SSL_set_cipher_list(server.get(), "ECDHE-RSA-AES128-GCM-SHA256"));
    ASSERT_FALSE(SSL_set_ciphersuites(server.get(), "BOGUS"));
    ERR_clear_error();
    CheckHandshake(client.get(), server.get(), expected);
  }
}

TEST_F(TLS13ServerCipherPreferenceTest, ContextSwitch) {
  UniquePtr<SSL_CTX> sni_ctx = CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(sni_ctx);
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(sni_ctx.get(), kServerOrder));
  SSL_CTX_clear_options(sni_ctx.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
  SSL_CTX_set_aes_hw_override_for_testing(server_ctx_.get(), false);
  SSL_CTX_set_tlsext_servername_callback(
      server_ctx_.get(), [](SSL *ssl, int *alert, void *arg) -> int {
        return SwitchContextForTest(ssl) ? SSL_TLSEXT_ERR_OK
                                         : SSL_TLSEXT_ERR_ALERT_FATAL;
      });
  ContextSwitchState state;
  state.ctx = sni_ctx.get();

  enum class Override {
    kNone,
    kSuites,
    kClearOption,
    kSetOption,
    kCopyDefault,
    kCopyExplicit,
  };
  const struct {
    Override mode;
    uint32_t expected;
  } kCases[] = {
      {Override::kNone, TLS1_3_CK_AES_256_GCM_SHA384},
      {Override::kSuites, TLS1_3_CK_AES_128_GCM_SHA256},
      {Override::kClearOption, TLS1_3_CK_CHACHA20_POLY1305_SHA256},
      {Override::kSetOption, TLS1_3_CK_AES_256_GCM_SHA384},
      {Override::kCopyDefault, TLS1_3_CK_CHACHA20_POLY1305_SHA256},
      {Override::kCopyExplicit, TLS1_3_CK_AES_128_GCM_SHA256},
  };
  for (const auto &test : kCases) {
    SCOPED_TRACE(static_cast<int>(test.mode));
    if (test.mode == Override::kSetOption) {
      SSL_CTX_clear_options(server_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
    } else {
      SSL_CTX_set_options(server_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
    }
    if (test.mode == Override::kCopyExplicit) {
      ASSERT_TRUE(SSL_CTX_set_ciphersuites(server_ctx_.get(), kClientOrder));
    }
    UniquePtr<SSL> client, server;
    ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx_.get(),
                                      server_ctx_.get()));
    ASSERT_TRUE(SSL_set_tlsext_host_name(client.get(), "sni.test"));
    ASSERT_TRUE(SSL_set_app_data(server.get(), &state));
    switch (test.mode) {
      case Override::kNone:
        break;
      case Override::kSuites:
        ASSERT_TRUE(SSL_set_ciphersuites(server.get(), kClientOrder));
        break;
      case Override::kClearOption:
        SSL_clear_options(server.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
        break;
      case Override::kSetOption:
        SSL_set_options(server.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
        break;
      case Override::kCopyDefault:
      case Override::kCopyExplicit:
        ASSERT_TRUE(SSL_set_strict_cipher_list(server.get(),
                                               "ECDHE-RSA-AES128-GCM-SHA256"));
        break;
    }
    CheckHandshake(client.get(), server.get(), test.expected);
    EXPECT_EQ(sni_ctx.get(), SSL_get_SSL_CTX(server.get()));
  }
}

TEST_F(TLS13ServerCipherPreferenceTest, EqualPreferenceGroup) {
  SSL_CTX_set_options(server_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
  SSL_CTX_set_aes_hw_override_for_testing(server_ctx_.get(), false);
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(
      server_ctx_.get(),
      "[TLS_AES_256_GCM_SHA384|TLS_AES_128_GCM_SHA256]:"
      "TLS_CHACHA20_POLY1305_SHA256"));
  // The client prefers ChaCha overall and AES-128 within the server's group.
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(
      client_ctx_.get(),
      "TLS_CHACHA20_POLY1305_SHA256:TLS_AES_128_GCM_SHA256:"
      "TLS_AES_256_GCM_SHA384"));
  CheckHandshake(TLS1_3_CK_AES_128_GCM_SHA256);
  // The first group still wins if its final member is not offered.
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(
      client_ctx_.get(),
      "TLS_CHACHA20_POLY1305_SHA256:TLS_AES_256_GCM_SHA384"));
  CheckHandshake(TLS1_3_CK_AES_256_GCM_SHA384);
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(client_ctx_.get(),
                                       "TLS_CHACHA20_POLY1305_SHA256"));
  CheckHandshake(TLS1_3_CK_CHACHA20_POLY1305_SHA256);
}

TEST_F(TLS13ServerCipherPreferenceTest, TicketsWithHelloRetryRequest) {
  ASSERT_TRUE(SSL_CTX_set1_groups_list(client_ctx_.get(), "X25519:P-256"));
  ASSERT_TRUE(SSL_CTX_set1_groups_list(server_ctx_.get(), "P-256"));
  SSL_CTX_set_session_cache_mode(client_ctx_.get(), SSL_SESS_CACHE_CLIENT);
  SSL_CTX_set_options(server_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
  SSL_CTX_set_aes_hw_override_for_testing(server_ctx_.get(), false);
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(server_ctx_.get(), kClientOrder));
  UniquePtr<SSL_SESSION> ticket =
      CreateClientSession(client_ctx_.get(), server_ctx_.get());
  ASSERT_TRUE(ticket);
  ASSERT_EQ(uint32_t{TLS1_3_CK_AES_128_GCM_SHA256},
            SSL_CIPHER_get_id(SSL_SESSION_get0_cipher(ticket.get())));

  for (bool change_selection : {false, true}) {
    SCOPED_TRACE(change_selection);
    if (change_selection) {
      // AES-128 remains allowed and first for the client, but moving AES-256
      // to the front on the server must select it and decline the old ticket.
      ASSERT_TRUE(SSL_CTX_set_ciphersuites(server_ctx_.get(), kServerOrder));
    }
    UniquePtr<SSL> client, server;
    ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx_.get(),
                                      server_ctx_.get()));
    ASSERT_TRUE(SSL_set_session(client.get(), ticket.get()));
    CheckHandshake(client.get(), server.get(),
                   change_selection ? TLS1_3_CK_AES_256_GCM_SHA384
                                    : TLS1_3_CK_AES_128_GCM_SHA256);
    for (SSL *ssl : {client.get(), server.get()}) {
      EXPECT_TRUE(SSL_used_hello_retry_request(ssl));
      EXPECT_EQ(!change_selection, SSL_session_reused(ssl));
    }
  }
}

#if defined(AWSLC_CRYPTO_POLICIES)
TEST_F(TLS13ServerCipherPreferenceTest, SystemPolicyOrderIsADefault) {
  if (SkipTempFileTests()) {
    GTEST_SKIP();
  }
  static const char kPolicyOrder[] =
      "TLS_AES_256_GCM_SHA384:TLS_AES_128_GCM_SHA256";
  TemporaryFile policy;
  ASSERT_TRUE(
      policy.Init(std::string("Ciphersuites = ") + kPolicyOrder + "\n"));
  SSL_CTX_set_options(server_ctx_.get(), SSL_OP_CIPHER_SERVER_PREFERENCE);
  SSL_CTX_set_aes_hw_override_for_testing(server_ctx_.get(), false);
  ssl_ctx_apply_crypto_policy(server_ctx_.get(), policy.path().c_str(),
                              /*is_dtls=*/false, /*version_locked=*/false);
  // The policy excludes ChaCha, but does not override the client's AES order.
  CheckHandshake(TLS1_3_CK_AES_128_GCM_SHA256);
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(server_ctx_.get(), kPolicyOrder));
  CheckHandshake(TLS1_3_CK_AES_256_GCM_SHA384);
}
#endif  // AWSLC_CRYPTO_POLICIES

TEST(SSLTest, SSLGetCiphersReturnsTLS13Custom) {
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);

  // Configure custom TLS 1.3 Ciphersuites
  SSL_CTX_set_ciphersuites(server_ctx.get(), "TLS_AES_128_GCM_SHA256");
  SSL_CTX_set_ciphersuites(client_ctx.get(),
                           "TLS_AES_128_GCM_SHA256:TLS_AES_256_GCM_SHA384");

  // Configure only TLS 1.3.
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(server_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(server_ctx.get(), TLS1_3_VERSION));

  bssl::UniquePtr<SSL> client, server;
  // Have to ensure config is not shed per current implementation of
  // SSL_get_ciphers.
  ASSERT_TRUE(ConnectClientAndServer(&client, &server, client_ctx.get(),
                                     server_ctx.get(), ClientConfig(), false));

  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));
  // Ensure default TLS 1.3 Ciphersuites are present
  const SSL_CIPHER *cipher1 =
      SSL_get_cipher_by_value(TLS1_3_CK_AES_128_GCM_SHA256 & 0xFFFF);
  ASSERT_TRUE(cipher1);
  const SSL_CIPHER *cipher2 =
      SSL_get_cipher_by_value(TLS1_3_CK_AES_256_GCM_SHA384 & 0xFFFF);
  ASSERT_TRUE(cipher2);
  const SSL_CIPHER *cipher3 =
      SSL_get_cipher_by_value(TLS1_3_CK_CHACHA20_POLY1305_SHA256 & 0xFFFF);
  ASSERT_TRUE(cipher3);

  STACK_OF(SSL_CIPHER) *client_ciphers = SSL_get_ciphers(client.get());
  STACK_OF(SSL_CIPHER) *server_ciphers = SSL_get_ciphers(server.get());

  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(client_ciphers, NULL, cipher1));
  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(client_ciphers, NULL, cipher2));
  ASSERT_FALSE(sk_SSL_CIPHER_find_awslc(client_ciphers, NULL, cipher3));

  ASSERT_TRUE(sk_SSL_CIPHER_find_awslc(server_ciphers, NULL, cipher1));
  ASSERT_FALSE(sk_SSL_CIPHER_find_awslc(server_ciphers, NULL, cipher2));
  ASSERT_FALSE(sk_SSL_CIPHER_find_awslc(server_ciphers, NULL, cipher3));
}

TEST(SSLTest, GetClientCiphersAfterHandshakeFailure1_3) {
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());

  // configure client to add fake ciphersuite
  SSL_CTX_set_grease_enabled(client_ctx.get(), 1);

  // There will be no cipher match, handshake will not succeed.
  ASSERT_TRUE(SSL_CTX_set_ciphersuites(
      client_ctx.get(), "TLS_AES_256_GCM_SHA384:TLS_CHACHA20_POLY1305_SHA256"));
  ASSERT_TRUE(
      SSL_CTX_set_ciphersuites(server_ctx.get(), "TLS_AES_128_GCM_SHA256"));

  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);

  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_3_VERSION));

  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                    server_ctx.get()));

  const unsigned char *tmp = nullptr;
  // Handshake not completed, getting ciphers should fail
  ASSERT_FALSE(SSL_client_hello_get0_ciphers(client.get(), &tmp));
  ASSERT_FALSE(SSL_client_hello_get0_ciphers(server.get(), &tmp));
  ASSERT_FALSE(tmp);

  // This should fail, but should be able to inspect client ciphers still
  ASSERT_FALSE(CompleteHandshakes(client.get(), server.get()));

  ASSERT_EQ(SSL_client_hello_get0_ciphers(client.get(), nullptr), (size_t)0);

  const unsigned char expected_cipher_bytes[] = {0x13, 0x02, 0x13, 0x03};
  const unsigned char *p = nullptr;

  // Expected size is 2 bytes more than |expected_cipher_bytes| to account for
  // grease value
  ASSERT_EQ(SSL_client_hello_get0_ciphers(server.get(), &p),
            sizeof(expected_cipher_bytes) + 2);

  // Grab the first 2 bytes and check grease value
  uint16_t grease_val = CRYPTO_load_u16_be(p);
  ASSERT_FALSE(SSL_get_cipher_by_value(grease_val));

  // Sanity check for first cipher ID after grease value
  uint16_t cipher_val = CRYPTO_load_u16_be(p + 2);
  ASSERT_TRUE(SSL_get_cipher_by_value((cipher_val)));

  // Check order and validity of the rest of the client cipher suites,
  // excluding the grease value (2nd byte onwards)
  ASSERT_EQ(Bytes(expected_cipher_bytes, sizeof(expected_cipher_bytes)),
            Bytes(p + 2, sizeof(expected_cipher_bytes)));

  // Parsed ciphersuite list should only have 2 valid ciphersuites as configured
  // (grease value should not be included). Even though the handshake fails,
  // client cipher data should be available through the server SSL object.
  ASSERT_TRUE(sk_SSL_CIPHER_num(server.get()->client_cipher_suites.get()) == 2);
}

TEST(SSLTest, GetClientCiphers1_3) {
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());

  // configure client to add fake ciphersuite
  SSL_CTX_set_grease_enabled(client_ctx.get(), 1);

  ASSERT_TRUE(SSL_CTX_set_ciphersuites(client_ctx.get(),
                                       "TLS_AES_128_GCM_SHA256:TLS_AES_256_GCM_"
                                       "SHA384:TLS_CHACHA20_POLY1305_SHA256"));

  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_3_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_3_VERSION));

  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                    server_ctx.get()));

  const unsigned char *tmp = nullptr;
  // Handshake not completed, getting ciphers should fail
  ASSERT_FALSE(SSL_client_hello_get0_ciphers(client.get(), &tmp));
  ASSERT_FALSE(SSL_client_hello_get0_ciphers(server.get(), &tmp));
  ASSERT_FALSE(tmp);

  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));

  ASSERT_EQ(SSL_client_hello_get0_ciphers(client.get(), nullptr), (size_t)0);

  const unsigned char expected_cipher_bytes[] = {0x13, 0x01, 0x13,
                                                 0x02, 0x13, 0x03};
  const unsigned char *p = nullptr;

  // Expected size is 2 bytes more than |expected_cipher_bytes| to account for
  // grease value
  ASSERT_EQ(SSL_client_hello_get0_ciphers(server.get(), &p),
            sizeof(expected_cipher_bytes) + 2);

  // Grab the first 2 bytes and check grease value
  uint16_t grease_val = CRYPTO_load_u16_be(p);
  ASSERT_FALSE(SSL_get_cipher_by_value(grease_val));

  // Sanity check for first cipher ID after grease value
  uint16_t cipher_val = CRYPTO_load_u16_be(p + 2);
  ASSERT_TRUE(SSL_get_cipher_by_value((cipher_val)));

  // Check order and validity of the rest of the client cipher suites,
  // excluding the grease value (2nd byte onwards)
  ASSERT_EQ(Bytes(expected_cipher_bytes, sizeof(expected_cipher_bytes)),
            Bytes(p + 2, sizeof(expected_cipher_bytes)));

  // Parsed ciphersuite list should only have 3 valid ciphersuites as configured
  // (grease value should not be included)
  ASSERT_TRUE(sk_SSL_CIPHER_num(server.get()->client_cipher_suites.get()) == 3);
}

TEST(SSLTest, GetClientCiphers1_2) {
  bssl::UniquePtr<SSL_CTX> client_ctx(SSL_CTX_new(TLS_method()));
  bssl::UniquePtr<SSL_CTX> server_ctx =
      CreateContextWithTestCertificate(TLS_method());

  // configure client to add fake ciphersuite
  SSL_CTX_set_grease_enabled(client_ctx.get(), 1);

  ASSERT_TRUE(SSL_CTX_set_cipher_list(client_ctx.get(),
                                      "TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384:"
                                      "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA"));
  ASSERT_TRUE(client_ctx);
  ASSERT_TRUE(server_ctx);
  ASSERT_TRUE(SSL_CTX_set_min_proto_version(client_ctx.get(), TLS1_2_VERSION));
  ASSERT_TRUE(SSL_CTX_set_max_proto_version(client_ctx.get(), TLS1_2_VERSION));

  bssl::UniquePtr<SSL> client, server;
  ASSERT_TRUE(CreateClientAndServer(&client, &server, client_ctx.get(),
                                    server_ctx.get()));

  const unsigned char *tmp = nullptr;
  // Handshake not completed, getting ciphers should fail
  ASSERT_FALSE(SSL_client_hello_get0_ciphers(client.get(), &tmp));
  ASSERT_FALSE(SSL_client_hello_get0_ciphers(server.get(), &tmp));
  ASSERT_FALSE(tmp);

  ASSERT_TRUE(CompleteHandshakes(client.get(), server.get()));

  ASSERT_EQ(SSL_client_hello_get0_ciphers(client.get(), nullptr), (size_t)0);

  const unsigned char expected_cipher_bytes[] = {0xC0, 0x2C, 0xC0, 0x13};
  const unsigned char *p = nullptr;

  // Expected size is 2 bytes more than |expected_cipher_bytes| to account for
  // grease value
  ASSERT_EQ(SSL_client_hello_get0_ciphers(server.get(), &p),
            sizeof(expected_cipher_bytes) + 2);

  // Grab the first 2 bytes and check grease value
  uint16_t grease_val = CRYPTO_load_u16_be(p);
  ASSERT_FALSE(SSL_get_cipher_by_value(grease_val));

  // Sanity check for first cipher ID after grease value
  uint16_t cipher_val = CRYPTO_load_u16_be(p + 2);
  ASSERT_TRUE(SSL_get_cipher_by_value((cipher_val)));

  // Check order and validity of the rest of the client cipher suites,
  // excluding the grease value (2nd byte onwards)
  ASSERT_EQ(Bytes(expected_cipher_bytes, sizeof(expected_cipher_bytes)),
            Bytes(p + 2, sizeof(expected_cipher_bytes)));

  // Parsed ciphersuite list should only have 2 valid ciphersuites as configured
  // (grease value should not be included)
  ASSERT_TRUE(sk_SSL_CIPHER_num(server.get()->client_cipher_suites.get()) == 2);
}


TEST(SSLTest, DISABLED_ApplyHandoffRemovesUnsupportedCiphers) {
  bssl::UniquePtr<SSL_CTX> server_ctx(SSL_CTX_new(TLS_method()));
  ASSERT_TRUE(server_ctx);
  bssl::UniquePtr<SSL> server(SSL_new(server_ctx.get()));
  ASSERT_TRUE(server);

  // handoff is a handoff message that has been artificially modified to pretend
  // that only cipher 0x0A is supported.  When it is applied to |server|, all
  // ciphers but that one should be removed.
  //
  // To make a new one of these, try sticking this in the |Handoff| test above:
  //
  // hexdump(stderr, "", handoff.data(), handoff.size());
  // sed -e 's/\(..\)/0x\1, /g'
  //
  // and modify serialize_features() to emit only cipher 0x0A.

  uint8_t handoff[] = {
      0x30, 0x81, 0x9a, 0x02, 0x01, 0x00, 0x04, 0x00, 0x04, 0x81, 0x82, 0x01,
      0x00, 0x00, 0x7e, 0x03, 0x03, 0x30, 0x8e, 0x8f, 0x79, 0xd2, 0x87, 0x39,
      0xc2, 0x23, 0x23, 0x13, 0xca, 0x3c, 0x80, 0x44, 0xfd, 0x80, 0x83, 0x62,
      0x3c, 0xcc, 0xf8, 0x76, 0xd3, 0x62, 0xbb, 0x54, 0xe3, 0xc4, 0x39, 0x24,
      0xa5, 0x00, 0x00, 0x1e, 0xc0, 0x2b, 0xc0, 0x2f, 0xc0, 0x2c, 0xc0, 0x30,
      0xcc, 0xa9, 0xcc, 0xa8, 0xc0, 0x09, 0xc0, 0x13, 0xc0, 0x0a, 0xc0, 0x14,
      0x00, 0x9c, 0x00, 0x9d, 0x00, 0x2f, 0x00, 0x35, 0x00, 0x0a, 0x01, 0x00,
      0x00, 0x37, 0x00, 0x17, 0x00, 0x00, 0xff, 0x01, 0x00, 0x01, 0x00, 0x00,
      0x0a, 0x00, 0x08, 0x00, 0x06, 0x00, 0x1d, 0x00, 0x17, 0x00, 0x18, 0x00,
      0x0b, 0x00, 0x02, 0x01, 0x00, 0x00, 0x23, 0x00, 0x00, 0x00, 0x0d, 0x00,
      0x14, 0x00, 0x12, 0x04, 0x03, 0x08, 0x04, 0x04, 0x01, 0x05, 0x03, 0x08,
      0x05, 0x05, 0x01, 0x08, 0x06, 0x06, 0x01, 0x02, 0x01, 0x04, 0x02, 0x00,
      0x0a, 0x04, 0x0a, 0x00, 0x15, 0x00, 0x17, 0x00, 0x18, 0x00, 0x19, 0x00,
      0x1d,
  };

  EXPECT_EQ(22u, sk_SSL_CIPHER_num(SSL_get_ciphers(server.get())));
  ASSERT_TRUE(
      SSL_apply_handoff(server.get(), {handoff, OPENSSL_ARRAY_SIZE(handoff)}));
  EXPECT_EQ(1u, sk_SSL_CIPHER_num(SSL_get_ciphers(server.get())));
}


TEST(SSLTest, ApplyHandoffRemovesUnsupportedCurves) {
  bssl::UniquePtr<SSL_CTX> server_ctx(SSL_CTX_new(TLS_method()));
  ASSERT_TRUE(server_ctx);
  bssl::UniquePtr<SSL> server(SSL_new(server_ctx.get()));
  ASSERT_TRUE(server);

  // handoff is a handoff message that has been artificially modified to pretend
  // that only one ECDH group is supported.  When it is applied to |server|, all
  // groups but that one should be removed.
  //
  // See |ApplyHandoffRemovesUnsupportedCiphers| for how to make a new one of
  // these.
  uint8_t handoff[] = {
      0x30, 0x81, 0xc0, 0x02, 0x01, 0x00, 0x04, 0x00, 0x04, 0x81, 0x82, 0x01,
      0x00, 0x00, 0x7e, 0x03, 0x03, 0x98, 0x30, 0xce, 0xd9, 0xb0, 0xdf, 0x5f,
      0x82, 0x05, 0x4a, 0x43, 0x67, 0x7e, 0xdb, 0x6a, 0x4f, 0x21, 0x18, 0x4e,
      0x0d, 0x94, 0x63, 0x18, 0x8b, 0x54, 0x89, 0xdb, 0x8b, 0x1d, 0x84, 0xbc,
      0x09, 0x00, 0x00, 0x1e, 0xc0, 0x2b, 0xc0, 0x2f, 0xc0, 0x2c, 0xc0, 0x30,
      0xcc, 0xa9, 0xcc, 0xa8, 0xc0, 0x09, 0xc0, 0x13, 0xc0, 0x0a, 0xc0, 0x14,
      0x00, 0x9c, 0x00, 0x9d, 0x00, 0x2f, 0x00, 0x35, 0x00, 0x0a, 0x01, 0x00,
      0x00, 0x37, 0x00, 0x17, 0x00, 0x00, 0xff, 0x01, 0x00, 0x01, 0x00, 0x00,
      0x0a, 0x00, 0x08, 0x00, 0x06, 0x00, 0x1d, 0x00, 0x17, 0x00, 0x18, 0x00,
      0x0b, 0x00, 0x02, 0x01, 0x00, 0x00, 0x23, 0x00, 0x00, 0x00, 0x0d, 0x00,
      0x14, 0x00, 0x12, 0x04, 0x03, 0x08, 0x04, 0x04, 0x01, 0x05, 0x03, 0x08,
      0x05, 0x05, 0x01, 0x08, 0x06, 0x06, 0x01, 0x02, 0x01, 0x04, 0x30, 0x00,
      0x02, 0x00, 0x0a, 0x00, 0x2f, 0x00, 0x35, 0x00, 0x8c, 0x00, 0x8d, 0x00,
      0x9c, 0x00, 0x9d, 0x13, 0x01, 0x13, 0x02, 0x13, 0x03, 0xc0, 0x09, 0xc0,
      0x0a, 0xc0, 0x13, 0xc0, 0x14, 0xc0, 0x2b, 0xc0, 0x2c, 0xc0, 0x2f, 0xc0,
      0x30, 0xc0, 0x35, 0xc0, 0x36, 0xcc, 0xa8, 0xcc, 0xa9, 0xcc, 0xac, 0x04,
      0x02, 0x00, 0x17,
  };

  // The zero length means that the default list of groups is used.
  EXPECT_EQ(0u, server->config->supported_group_list.size());
  ASSERT_TRUE(
      SSL_apply_handoff(server.get(), {handoff, OPENSSL_ARRAY_SIZE(handoff)}));
  EXPECT_EQ(1u, server->config->supported_group_list.size());
}

BSSL_NAMESPACE_END
