// Written by Dr Stephen N Henson (steve@openssl.org) for the OpenSSL project.
// Copyright (c) 2003 The OpenSSL Project.  All rights reserved.
// SPDX-License-Identifier: Apache-2.0

#include <stdio.h>
#include <string.h>

#include <openssl/asn1t.h>
#include <openssl/bytestring.h>
#include <openssl/conf.h>
#include <openssl/err.h>
#include <openssl/mem.h>
#include <openssl/obj.h>
#include <openssl/x509.h>

#include "../internal.h"
#include "internal.h"


static void *v2i_NAME_CONSTRAINTS(const X509V3_EXT_METHOD *method,
                                  const X509V3_CTX *ctx,
                                  const STACK_OF(CONF_VALUE) *nval);
static int i2r_NAME_CONSTRAINTS(const X509V3_EXT_METHOD *method, void *a,
                                BIO *bp, int ind);
static int do_i2r_name_constraints(const X509V3_EXT_METHOD *method,
                                   STACK_OF(GENERAL_SUBTREE) *trees, BIO *bp,
                                   int ind, const char *name);
static int print_nc_ipadd(BIO *bp, const ASN1_OCTET_STRING *ip);

static int nc_match(GENERAL_NAME *gen, NAME_CONSTRAINTS *nc);
static int nc_match_single(GENERAL_NAME *sub, GENERAL_NAME *gen,
                           int excluding);
static int nc_dn(X509_NAME *sub, X509_NAME *nm, int excluding);
static int nc_dns(const ASN1_IA5STRING *sub, const ASN1_IA5STRING *dns,
                  int excluding);
static int nc_email(const ASN1_IA5STRING *sub, const ASN1_IA5STRING *eml,
                    int excluding);
static int nc_uri(const ASN1_IA5STRING *uri, const ASN1_IA5STRING *base);
static int nc_ip(const ASN1_OCTET_STRING *ip, const ASN1_OCTET_STRING *base);

const X509V3_EXT_METHOD v3_name_constraints = {
    NID_name_constraints,
    0,
    ASN1_ITEM_ref(NAME_CONSTRAINTS),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    v2i_NAME_CONSTRAINTS,
    i2r_NAME_CONSTRAINTS,
    0,
    NULL,
};

ASN1_SEQUENCE(GENERAL_SUBTREE) = {
    ASN1_SIMPLE(GENERAL_SUBTREE, base, GENERAL_NAME),
    ASN1_IMP_OPT(GENERAL_SUBTREE, minimum, ASN1_INTEGER, 0),
    ASN1_IMP_OPT(GENERAL_SUBTREE, maximum, ASN1_INTEGER, 1),
} ASN1_SEQUENCE_END(GENERAL_SUBTREE)

ASN1_SEQUENCE(NAME_CONSTRAINTS) = {
    ASN1_IMP_SEQUENCE_OF_OPT(NAME_CONSTRAINTS, permittedSubtrees,
                             GENERAL_SUBTREE, 0),
    ASN1_IMP_SEQUENCE_OF_OPT(NAME_CONSTRAINTS, excludedSubtrees,
                             GENERAL_SUBTREE, 1),
} ASN1_SEQUENCE_END(NAME_CONSTRAINTS)


IMPLEMENT_ASN1_ALLOC_FUNCTIONS(GENERAL_SUBTREE)
IMPLEMENT_ASN1_ALLOC_FUNCTIONS(NAME_CONSTRAINTS)

static void *v2i_NAME_CONSTRAINTS(const X509V3_EXT_METHOD *method,
                                  const X509V3_CTX *ctx,
                                  const STACK_OF(CONF_VALUE) *nval) {
  STACK_OF(GENERAL_SUBTREE) **ptree = NULL;
  NAME_CONSTRAINTS *ncons = NULL;
  GENERAL_SUBTREE *sub = NULL;
  ncons = NAME_CONSTRAINTS_new();
  if (!ncons) {
    goto err;
  }
  for (size_t i = 0; i < sk_CONF_VALUE_num(nval); i++) {
    const CONF_VALUE *val = sk_CONF_VALUE_value(nval, i);
    CONF_VALUE tval;
    if (!strncmp(val->name, "permitted", 9) && val->name[9]) {
      ptree = &ncons->permittedSubtrees;
      tval.name = val->name + 10;
    } else if (!strncmp(val->name, "excluded", 8) && val->name[8]) {
      ptree = &ncons->excludedSubtrees;
      tval.name = val->name + 9;
    } else {
      OPENSSL_PUT_ERROR(X509V3, X509V3_R_INVALID_SYNTAX);
      goto err;
    }
    tval.value = val->value;
    sub = GENERAL_SUBTREE_new();
    if (!v2i_GENERAL_NAME_ex(sub->base, method, ctx, &tval, 1)) {
      goto err;
    }
    if (!*ptree) {
      *ptree = sk_GENERAL_SUBTREE_new_null();
    }
    if (!*ptree || !sk_GENERAL_SUBTREE_push(*ptree, sub)) {
      goto err;
    }
    sub = NULL;
  }

  return ncons;

err:
  NAME_CONSTRAINTS_free(ncons);
  GENERAL_SUBTREE_free(sub);
  return NULL;
}

static int i2r_NAME_CONSTRAINTS(const X509V3_EXT_METHOD *method, void *a,
                                BIO *bp, int ind) {
  NAME_CONSTRAINTS *ncons = a;
  do_i2r_name_constraints(method, ncons->permittedSubtrees, bp, ind,
                          "Permitted");
  do_i2r_name_constraints(method, ncons->excludedSubtrees, bp, ind, "Excluded");
  return 1;
}

static int do_i2r_name_constraints(const X509V3_EXT_METHOD *method,
                                   STACK_OF(GENERAL_SUBTREE) *trees, BIO *bp,
                                   int ind, const char *name) {
  GENERAL_SUBTREE *tree;
  size_t i;
  if (sk_GENERAL_SUBTREE_num(trees) > 0) {
    BIO_printf(bp, "%*s%s:\n", ind, "", name);
  }
  for (i = 0; i < sk_GENERAL_SUBTREE_num(trees); i++) {
    tree = sk_GENERAL_SUBTREE_value(trees, i);
    BIO_printf(bp, "%*s", ind + 2, "");
    if (tree == NULL) {
      return 0;
    }
    if (tree->base->type == GEN_IPADD) {
      print_nc_ipadd(bp, tree->base->d.ip);
    } else {
      GENERAL_NAME_print(bp, tree->base);
    }
    BIO_puts(bp, "\n");
  }
  return 1;
}

static int print_nc_ipadd(BIO *bp, const ASN1_OCTET_STRING *ip) {
  int i, len;
  unsigned char *p;
  p = ip->data;
  len = ip->length;
  BIO_puts(bp, "IP:");
  if (len == 8) {
    BIO_printf(bp, "%d.%d.%d.%d/%d.%d.%d.%d", p[0], p[1], p[2], p[3], p[4],
               p[5], p[6], p[7]);
  } else if (len == 32) {
    for (i = 0; i < 16; i++) {
      uint16_t v = ((uint16_t)p[0] << 8) | p[1];
      BIO_printf(bp, "%X", v);
      p += 2;
      if (i == 7) {
        BIO_puts(bp, "/");
      } else if (i != 15) {
        BIO_puts(bp, ":");
      }
    }
  } else {
    BIO_printf(bp, "IP Address:<invalid>");
  }
  return 1;
}

//-
// Check a certificate conforms to a specified set of constraints.
// Return values:
//   X509_V_OK: All constraints obeyed.
//   X509_V_ERR_PERMITTED_VIOLATION: Permitted subtree violation.
//   X509_V_ERR_EXCLUDED_VIOLATION: Excluded subtree violation.
//   X509_V_ERR_SUBTREE_MINMAX: Min or max values present and matching type.
//   X509_V_ERR_UNSPECIFIED: Unspecified error.
//   X509_V_ERR_UNSUPPORTED_CONSTRAINT_TYPE: Unsupported constraint type.
//   X509_V_ERR_UNSUPPORTED_CONSTRAINT_SYNTAX: Bad or unsupported constraint
//     syntax.
//   X509_V_ERR_UNSUPPORTED_NAME_SYNTAX: Bad or unsupported syntax of name.

int NAME_CONSTRAINTS_check(X509 *x, NAME_CONSTRAINTS *nc) {
  int r, i;
  size_t j;
  X509_NAME *nm;

  nm = X509_get_subject_name(x);

  // Guard against certificates with an excessive number of names or
  // constraints causing a computationally expensive name constraints
  // check.
  size_t name_count =
      X509_NAME_entry_count(nm) + sk_GENERAL_NAME_num(x->altname);
  size_t constraint_count = sk_GENERAL_SUBTREE_num(nc->permittedSubtrees) +
                            sk_GENERAL_SUBTREE_num(nc->excludedSubtrees);
  size_t check_count = constraint_count * name_count;
  if (name_count < (size_t)X509_NAME_entry_count(nm) ||
      constraint_count < sk_GENERAL_SUBTREE_num(nc->permittedSubtrees) ||
      (constraint_count && check_count / constraint_count != name_count) ||
      check_count > 1 << 20) {
    return X509_V_ERR_UNSPECIFIED;
  }

  if (X509_NAME_entry_count(nm) > 0) {
    GENERAL_NAME gntmp;
    gntmp.type = GEN_DIRNAME;
    gntmp.d.directoryName = nm;

    r = nc_match(&gntmp, nc);

    if (r != X509_V_OK) {
      return r;
    }

    gntmp.type = GEN_EMAIL;

    // Process any email address attributes in subject name

    for (i = -1;;) {
      i = X509_NAME_get_index_by_NID(nm, NID_pkcs9_emailAddress, i);
      if (i == -1) {
        break;
      }
      const X509_NAME_ENTRY *ne = X509_NAME_get_entry(nm, i);
      gntmp.d.rfc822Name = X509_NAME_ENTRY_get_data(ne);
      if (gntmp.d.rfc822Name->type != V_ASN1_IA5STRING) {
        return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
      }

      r = nc_match(&gntmp, nc);

      if (r != X509_V_OK) {
        return r;
      }
    }
  }

  for (j = 0; j < sk_GENERAL_NAME_num(x->altname); j++) {
    GENERAL_NAME *gen = sk_GENERAL_NAME_value(x->altname, j);
    r = nc_match(gen, nc);
    if (r != X509_V_OK) {
      return r;
    }
  }

  return X509_V_OK;
}

int cn2dnsid(ASN1_STRING *cn, unsigned char **dnsid, size_t *idlen) {
  assert(dnsid != NULL && idlen != NULL);

  // Don't leave outputs uninitialized
  *dnsid = NULL;
  *idlen = 0;

  // Per RFC 6125, DNS-IDs representing internationalized domain names appear
  // in certificates in A-label encoded form:
  //
  // https://tools.ietf.org/html/rfc6125#section-6.4.2
  //
  // The same applies to CNs which are intended to represent DNS names.
  // However, while in the SAN DNS-IDs are IA5Strings, as CNs they may be
  // needlessly encoded in 16-bit Unicode.  We perform a conversion to UTF-8
  // to ensure that we get an ASCII representation of any CNs that are
  // representable as ASCII, but just not encoded as ASCII.  The UTF-8 form
  // may contain some non-ASCII octets, and that's fine, such CNs are not
  // valid legacy DNS names.
  //
  // Note, 'int' is the return type of ASN1_STRING_to_UTF8() so that's what
  // we must use for 'utf8_length'.
  unsigned char *utf8_value = NULL;
  int utf8_length = ASN1_STRING_to_UTF8(&utf8_value, cn);
  if (utf8_length < 0) {
    return X509_V_ERR_OUT_OF_MEM;
  }

  // Some certificates have had names that include a *trailing* NUL byte.
  // Remove these harmless NUL characters. They would otherwise yield false
  // alarms with the following embedded NUL check.
  while (utf8_length > 0 && utf8_value[utf8_length - 1] == '\0') {
    --utf8_length;
  }

  // Reject *embedded* NULs
  if (OPENSSL_memchr(utf8_value, 0, utf8_length) != NULL) {
    OPENSSL_free(utf8_value);
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  int isdnsname = 0;
  int has_non_dns_char = 0;

  // Per RFC 6125 Section 6.4.3, a wildcard DNS-ID uses a leading "*." covering
  // the first label. Skip past it for validation, but return the full value so
  // |nc_dns| can match it against name constraints.
  int check_start = 0;
  if (utf8_length > 2 && utf8_value[0] == '*' && utf8_value[1] == '.') {
    check_start = 2;
  }

  // Classify multi-label CNs for DNS constraints, allowing '_' and boundary
  // hyphens. A trailing dot does not change classification. These forms can
  // match literally in |X509_check_host|, so they must not bypass constraints.
  //
  // Single-label CNs, empty labels, and punctuation such as ':' retain their
  // legacy exemption, even when hostname matching accepts them.
  //
  // DNS-shaped names containing non-ASCII bytes, whitespace, or control
  // characters are rejected below. RFC 6125 Section 6.4.2 requires IDNs in
  // A-label (punycode) form.
  for (int i = check_start; i < utf8_length; ++i) {
    const unsigned char c = utf8_value[i];

    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
        (c >= '0' && c <= '9') || c == '_' || c == '-') {
      continue;
    }

    if (c >= 0x80 || c <= 0x20 || c == 0x7F) {
      has_non_dns_char = 1;
      continue;
    }

    // An interior dot must not introduce an empty label.
    if (c == '.' && i > check_start && i < utf8_length - 1 &&
        utf8_value[i + 1] != '.') {
      isdnsname = 1;
      continue;
    }
    // |nc_dns| removes a trailing dot. Preserve |isdnsname| so it cannot
    // bypass either constraint checking or the syntax rejection below.
    if (c == '.' && i == utf8_length - 1 && isdnsname) {
      continue;
    }
    isdnsname = 0;
    break;
  }

  if (isdnsname && has_non_dns_char) {
    // Multi-label CN with non-ASCII bytes or control characters. This
    // resembles a DNS name but contains characters not permitted in DNS.
    OPENSSL_free(utf8_value);
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  if (isdnsname) {
    *dnsid = utf8_value;
    *idlen = (size_t)utf8_length;
    return X509_V_OK;
  }
  OPENSSL_free(utf8_value);
  return X509_V_OK;
}

static int has_dns_constraint(const STACK_OF(GENERAL_SUBTREE) *subtrees) {
  for (size_t i = 0; i < sk_GENERAL_SUBTREE_num(subtrees); i++) {
    if (sk_GENERAL_SUBTREE_value(subtrees, i)->base->type == GEN_DNS) {
      return 1;
    }
  }
  return 0;
}

// Check CN against DNS-ID name constraints.
int NAME_CONSTRAINTS_check_CN(X509 *x, NAME_CONSTRAINTS *nc) {
  // CN syntax errors must not reject certificates under unrelated constraints.
  if (!has_dns_constraint(nc->permittedSubtrees) &&
      !has_dns_constraint(nc->excludedSubtrees)) {
    return X509_V_OK;
  }

  int ret = 0;
  const X509_NAME *nm = X509_get_subject_name(x);
  ASN1_STRING stmp = {.length = 0, .type = V_ASN1_IA5STRING, .data = NULL, .flags = 0};
  GENERAL_NAME gntmp = {.type = GEN_DNS, .d = {.dNSName = &stmp}};

  // Process any commonName attributes in subject name
  for (int i = -1;;) {
    X509_NAME_ENTRY *ne = NULL;
    ASN1_STRING *cn = NULL;
    unsigned char *idval = NULL;
    size_t idlen = 0;

    i = X509_NAME_get_index_by_NID(nm, NID_commonName, i);
    if (i == -1) {
      break;
    }
    ne = X509_NAME_get_entry(nm, i);
    cn = X509_NAME_ENTRY_get_data(ne);

    // Only process attributes that look like host names
    if ((ret = cn2dnsid(cn, &idval, &idlen)) != X509_V_OK) {
      return ret;
    }
    if (idlen == 0) {
      continue;
    }

    stmp.length = idlen;
    stmp.data = idval;
    ret = nc_match(&gntmp, nc);
    OPENSSL_free(idval);
    if (ret != X509_V_OK) {
      return ret;
    }
  }
  return X509_V_OK;
}

static int nc_match(GENERAL_NAME *gen, NAME_CONSTRAINTS *nc) {
  GENERAL_SUBTREE *sub;
  int r, match = 0;
  size_t i;

  // Permitted subtrees: if any subtrees exist of matching the type at
  // least one subtree must match.

  for (i = 0; i < sk_GENERAL_SUBTREE_num(nc->permittedSubtrees); i++) {
    sub = sk_GENERAL_SUBTREE_value(nc->permittedSubtrees, i);
    if (gen->type != sub->base->type) {
      continue;
    }
    if (sub->minimum || sub->maximum) {
      return X509_V_ERR_SUBTREE_MINMAX;
    }
    // If we already have a match don't bother trying any more
    if (match == 2) {
      continue;
    }
    if (match == 0) {
      match = 1;
    }
    r = nc_match_single(gen, sub->base, /*excluding=*/0);
    if (r == X509_V_OK) {
      match = 2;
    } else if (r != X509_V_ERR_PERMITTED_VIOLATION) {
      return r;
    }
  }

  if (match == 1) {
    return X509_V_ERR_PERMITTED_VIOLATION;
  }

  // Excluded subtrees: must not match any of these

  for (i = 0; i < sk_GENERAL_SUBTREE_num(nc->excludedSubtrees); i++) {
    sub = sk_GENERAL_SUBTREE_value(nc->excludedSubtrees, i);
    if (gen->type != sub->base->type) {
      continue;
    }
    if (sub->minimum || sub->maximum) {
      return X509_V_ERR_SUBTREE_MINMAX;
    }

    r = nc_match_single(gen, sub->base, /*excluding=*/1);
    if (r == X509_V_OK) {
      return X509_V_ERR_EXCLUDED_VIOLATION;
    } else if (r != X509_V_ERR_PERMITTED_VIOLATION) {
      return r;
    }
  }

  return X509_V_OK;
}

static int nc_match_single(GENERAL_NAME *gen, GENERAL_NAME *base,
                           int excluding) {
  switch (base->type) {
    case GEN_DIRNAME:
      return nc_dn(gen->d.directoryName, base->d.directoryName, excluding);

    case GEN_DNS:
      return nc_dns(gen->d.dNSName, base->d.dNSName, excluding);

    case GEN_EMAIL:
      return nc_email(gen->d.rfc822Name, base->d.rfc822Name, excluding);

    case GEN_URI:
      return nc_uri(gen->d.uniformResourceIdentifier,
                    base->d.uniformResourceIdentifier);

    case GEN_IPADD:
      return nc_ip(gen->d.iPAddress, base->d.iPAddress);

    default:
      return X509_V_ERR_UNSUPPORTED_CONSTRAINT_TYPE;
  }
}

// A canonical name encoding is its RDNs concatenated, each a DER SET OF
// AttributeTypeAndValue whose values |asn1_string_canon| has folded. Folding
// rewrites every DirectoryString type to UTF8String and leaves every other
// type's tag alone, so two canonical values of one attribute type compare
// exactly where their tags agree and may hide a match where they do not.
// x500UniqueIdentifier is defined as a BIT STRING and x121Address as a
// NumericString, so such a value is not hypothetical.

// nc_dn_attr is one attribute of a canonical RDN.
struct nc_dn_attr {
  // attr is the whole AttributeTypeAndValue.
  CBS attr;
  // type is the attribute type.
  CBS type;
  // tag is the tag of the attribute value.
  CBS_ASN1_TAG tag;
};

// nc_dn_next_attr takes the next attribute of the canonical RDN |rdn| into
// |out|. It returns one on success and zero if |rdn| does not parse.
static int nc_dn_next_attr(CBS *rdn, struct nc_dn_attr *out) {
  if (!CBS_get_asn1_element(rdn, &out->attr, CBS_ASN1_SEQUENCE)) {
    return 0;
  }
  CBS copy, body, value;
  CBS_init(&copy, CBS_data(&out->attr), CBS_len(&out->attr));
  return CBS_get_asn1(&copy, &body, CBS_ASN1_SEQUENCE) &&
         CBS_get_asn1_element(&body, &out->type, CBS_ASN1_OBJECT) &&
         CBS_get_any_asn1(&body, &value, &out->tag) && CBS_len(&body) == 0;
}

// nc_dn_cmp_attr orders two canonical attributes as DER orders the members of a
// SET OF: by their encodings, with a prefix ahead of what extends it.
static int nc_dn_cmp_attr(const struct nc_dn_attr *a,
                          const struct nc_dn_attr *b) {
  size_t a_len = CBS_len(&a->attr), b_len = CBS_len(&b->attr);
  int cmp = OPENSSL_memcmp(CBS_data(&a->attr), CBS_data(&b->attr),
                           a_len < b_len ? a_len : b_len);
  if (cmp != 0) {
    return cmp;
  }
  if (a_len == b_len) {
    return 0;
  }
  return a_len < b_len ? -1 : 1;
}

enum nc_rdn_result {
  // nc_rdn_equal: the two RDNs have the same canonical encoding.
  nc_rdn_equal,
  // nc_rdn_differs: no pair of values could render the two RDNs equal.
  nc_rdn_differs,
  // nc_rdn_unknown: folding may have hidden a match.
  nc_rdn_unknown,
};

// nc_dn_compare_rdn compares one canonical RDN of a name against the RDN at
// the same position in a name constraint.
static enum nc_rdn_result nc_dn_compare_rdn(CBS nm_rdn, CBS base_rdn) {
  if (CBS_mem_equal(&nm_rdn, CBS_data(&base_rdn), CBS_len(&base_rdn))) {
    return nc_rdn_equal;
  }

  // The constraint's RDN bounds how much of the name's RDN the merge below has
  // to read, so that a name packed with attributes costs no more against one
  // subtree than the comparison this guards. An attribute takes at least two
  // bytes to encode, so the constraint cannot pair off against more attributes
  // than half its length.
  size_t base_attrs_bound = CBS_len(&base_rdn) / 2;

  // Merge the two RDNs. DER orders the members of a SET OF, so attributes that
  // encode alike meet and the rest fall out as attributes only one RDN holds.
  // The order is checked as the merge runs, because mispairing an attribute
  // would hide a difference rather than invent one.
  struct nc_dn_attr nm, base, nm_prev, base_prev, nm_only, base_only;
  OPENSSL_memset(&nm_only, 0, sizeof(nm_only));
  OPENSSL_memset(&base_only, 0, sizeof(base_only));
  int have_nm = 0, have_base = 0, have_nm_prev = 0, have_base_prev = 0;
  size_t nm_only_count = 0, base_only_count = 0, unfoldable_count = 0;
  for (;;) {
    if (!have_nm && CBS_len(&nm_rdn) != 0) {
      if (!nc_dn_next_attr(&nm_rdn, &nm) ||
          (have_nm_prev && nc_dn_cmp_attr(&nm_prev, &nm) > 0)) {
        return nc_rdn_unknown;
      }
      nm_prev = nm;
      have_nm_prev = 1;
      have_nm = 1;
    }
    if (!have_base && CBS_len(&base_rdn) != 0) {
      if (!nc_dn_next_attr(&base_rdn, &base) ||
          (have_base_prev && nc_dn_cmp_attr(&base_prev, &base) > 0)) {
        return nc_rdn_unknown;
      }
      base_prev = base;
      have_base_prev = 1;
      have_base = 1;
    }
    if (!have_nm && !have_base) {
      break;
    }
    // An attribute the other RDN has run out of sorts as the lesser of the two.
    int cmp = !have_nm ? 1 : (!have_base ? -1 : nc_dn_cmp_attr(&nm, &base));
    if (cmp == 0) {
      have_nm = 0;
      have_base = 0;
      continue;
    }
    const struct nc_dn_attr *only = cmp < 0 ? &nm : &base;
    if (cmp < 0) {
      nm_only = nm;
      nm_only_count++;
      have_nm = 0;
      if (nm_only_count > base_attrs_bound) {
        // The name's RDN holds more attributes than the constraint's, so no
        // pairing of their values can encode equal.
        return nc_rdn_differs;
      }
    } else {
      base_only = base;
      base_only_count++;
      have_base = 0;
    }
    if (only->tag != CBS_ASN1_UTF8STRING) {
      unfoldable_count++;
    }
  }

  if (nm_only_count != base_only_count) {
    // The RDNs hold different numbers of attributes, so no pairing of their
    // values can encode equal.
    return nc_rdn_differs;
  }
  // Each attribute only one RDN holds must pair off with one only the other
  // holds, and such a pair can encode equal only where folding left one of
  // their two tags alone. One unfoldable value cannot cover two pairs.
  if (unfoldable_count < nm_only_count) {
    return nc_rdn_differs;
  }
  if (nm_only_count == 1 &&
      (!CBS_mem_equal(&nm_only.type, CBS_data(&base_only.type),
                      CBS_len(&base_only.type)) ||
       nm_only.tag == base_only.tag)) {
    // The one pairing left needs a shared attribute type and tags folding has
    // left apart.
    return nc_rdn_differs;
  }
  return nc_rdn_unknown;
}

// nc_dn_may_match returns one if |base| may still be a prefix of |nm| though
// their canonical encodings say otherwise.
static int nc_dn_may_match(const X509_NAME *nm, const X509_NAME *base) {
  CBS nm_canon, base_canon;
  CBS_init(&nm_canon, nm->canon_enc, nm->canon_enclen);
  CBS_init(&base_canon, base->canon_enc, base->canon_enclen);
  int unknown = 0;
  while (CBS_len(&base_canon) != 0) {
    if (CBS_len(&nm_canon) == 0) {
      // |nm| holds fewer RDNs than the constraint, so no value in it can
      // bring |nm| inside the subtree.
      return 0;
    }
    CBS nm_rdn, base_rdn;
    if (!CBS_get_asn1(&nm_canon, &nm_rdn, CBS_ASN1_SET) ||
        !CBS_get_asn1(&base_canon, &base_rdn, CBS_ASN1_SET)) {
      return 1;
    }
    enum nc_rdn_result result = nc_dn_compare_rdn(nm_rdn, base_rdn);
    if (result == nc_rdn_differs) {
      return 0;
    }
    if (result == nc_rdn_unknown) {
      unknown = 1;
    }
  }
  return unknown;
}

// directoryName name constraint matching. The canonical encoding of
// X509_NAME makes this comparison easy. It is matched if the subtree is a
// subset of the name.

static int nc_dn(X509_NAME *nm, X509_NAME *base, int excluding) {
  // Ensure canonical encodings are up to date.
  if (nm->modified && i2d_X509_NAME(nm, NULL) < 0) {
    return X509_V_ERR_OUT_OF_MEM;
  }
  if (base->modified && i2d_X509_NAME(base, NULL) < 0) {
    return X509_V_ERR_OUT_OF_MEM;
  }
  if (base->canon_enclen <= nm->canon_enclen &&
      OPENSSL_memcmp(base->canon_enc, nm->canon_enc, base->canon_enclen) == 0) {
    return X509_V_OK;
  }
  // An excluded subtree must fail closed where the comparison above cannot be
  // trusted. Attribute values are an ANY DEFINED BY type, so either name may
  // carry a value canonicalization does not fold, and the comparison would then
  // miss a name that renders inside the excluded subtree.
  if (excluding && nc_dn_may_match(nm, base)) {
    return X509_V_ERR_EXCLUDED_VIOLATION;
  }
  return X509_V_ERR_PERMITTED_VIOLATION;
}

static int starts_with(const CBS *cbs, uint8_t c) {
  return CBS_len(cbs) > 0 && CBS_data(cbs)[0] == c;
}

static int starts_with_str(const CBS *cbs, const char *str, size_t str_len) {
  return CBS_len(cbs) >= str_len &&
         !OPENSSL_memcmp(CBS_data(cbs), str, str_len);
}

static int ends_with_byte(const CBS *cbs, uint8_t c) {
  return CBS_len(cbs) > 0 && CBS_data(cbs)[CBS_len(cbs) - 1] == c;
}

static int equal_case(const CBS *a, const CBS *b) {
  if (CBS_len(a) != CBS_len(b)) {
    return 0;
  }
  // Note we cannot use |OPENSSL_strncasecmp| because that would stop
  // iterating at NUL.
  const uint8_t *a_data = CBS_data(a), *b_data = CBS_data(b);
  for (size_t i = 0; i < CBS_len(a); i++) {
    if (OPENSSL_tolower(a_data[i]) != OPENSSL_tolower(b_data[i])) {
      return 0;
    }
  }
  return 1;
}

static int has_suffix_case(const CBS *a, const CBS *b) {
  if (CBS_len(a) < CBS_len(b)) {
    return 0;
  }
  CBS copy = *a;
  CBS_skip(&copy, CBS_len(a) - CBS_len(b));
  return equal_case(&copy, b);
}

static int nc_dns(const ASN1_IA5STRING *dns, const ASN1_IA5STRING *base,
                  int excluding) {
  CBS dns_cbs, base_cbs;
  CBS_init(&dns_cbs, dns->data, dns->length);
  CBS_init(&base_cbs, base->data, base->length);

  // Empty matches everything
  if (CBS_len(&base_cbs) == 0) {
    return X509_V_OK;
  }

  // Normalize absolute DNS names by removing the trailing dot, if any.
  if (ends_with_byte(&dns_cbs, '.')) {
    uint8_t unused;
    CBS_get_last_u8(&dns_cbs, &unused);
  }
  if (ends_with_byte(&base_cbs, '.')) {
    uint8_t unused;
    CBS_get_last_u8(&base_cbs, &unused);
  }

  // Wildcard partial-match handling ("*.bar.com" matching name constraint
  // "foo.bar.com"). This only handles the case where the dnsname and the
  // constraint match after removing the leftmost label, otherwise it is handled
  // by falling through to the check of whether the dnsname is fully within or
  // fully outside of the constraint.
  if (excluding && starts_with_str(&dns_cbs, "*.", 2)) {
    CBS unused;
    CBS base_parent_cbs = base_cbs;
    CBS dns_parent_cbs = dns_cbs;
    CBS_skip(&dns_parent_cbs, 2);
    if (CBS_get_until_first(&base_parent_cbs, &unused, '.') &&
        CBS_skip(&base_parent_cbs, 1)) {
      if (equal_case(&dns_parent_cbs, &base_parent_cbs)) {
        return X509_V_OK;
      }
    }
  }

  // If |base_cbs| begins with a '.', do a simple suffix comparison. This is
  // not part of RFC5280, but is part of OpenSSL's original behavior.
  if (starts_with(&base_cbs, '.')) {
    if (has_suffix_case(&dns_cbs, &base_cbs)) {
      return X509_V_OK;
    }
    return X509_V_ERR_PERMITTED_VIOLATION;
  }

  // Otherwise can add zero or more components on the left so compare RHS
  // and if dns is longer and expect '.' as preceding character.
  if (CBS_len(&dns_cbs) > CBS_len(&base_cbs)) {
    uint8_t dot;
    if (!CBS_skip(&dns_cbs, CBS_len(&dns_cbs) - CBS_len(&base_cbs) - 1) ||
        !CBS_get_u8(&dns_cbs, &dot) || dot != '.') {
      return X509_V_ERR_PERMITTED_VIOLATION;
    }
  }

  if (!equal_case(&dns_cbs, &base_cbs)) {
    return X509_V_ERR_PERMITTED_VIOLATION;
  }

  return X509_V_OK;
}

// Returns 1 if |cbs| contains only characters valid in an RFC 5321 Sec.4.1.2
// local-part atom (atext per RFC 5322 Sec.3.2.3). RFC 5322 allows quoted
// local-parts which may contain '@' characters. Rather than parsing
// quoted-strings, we reject local-parts containing non-atext characters.
static int is_valid_rfc822_local_part(const CBS *cbs) {
  if (CBS_len(cbs) == 0) {
    return 0;
  }
  for (size_t i = 0; i < CBS_len(cbs); i++) {
    uint8_t c = CBS_data(cbs)[i];
    if (!(OPENSSL_isalnum(c) || c == '!' || c == '#' || c == '$' ||
          c == '%' || c == '&' || c == '\'' || c == '*' || c == '+' ||
          c == '-' || c == '/' || c == '=' || c == '?' || c == '^' ||
          c == '_' || c == '`' || c == '{' || c == '|' || c == '}' ||
          c == '~' || c == '.')) {
      return 0;
    }
  }
  return 1;
}

// Returns 1 if |cbs| is a DNS domain name per RFC 1034 Sec.3.5, as relaxed by
// RFC 1123 Sec.2.1: one or more labels separated by '.', each 1 to 63
// alphanumerics and hyphens, beginning and ending with an alphanumeric.
static int is_valid_rfc822_domain(const CBS *cbs) {
  const uint8_t *data = CBS_data(cbs);
  size_t len = CBS_len(cbs);
  size_t label_len = 0;
  for (size_t i = 0; i < len; i++) {
    uint8_t c = data[i];
    if (c == '.') {
      // Reject empty labels and labels ending in a hyphen.
      if (label_len == 0 || data[i - 1] == '-') {
        return 0;
      }
      label_len = 0;
    } else if (OPENSSL_isalnum(c) || (c == '-' && label_len > 0)) {
      if (++label_len > 63) {
        return 0;
      }
    } else {
      return 0;
    }
  }
  return label_len > 0 && data[len - 1] != '-';
}

static int nc_email(const ASN1_IA5STRING *eml, const ASN1_IA5STRING *base,
                    int excluding) {
  CBS eml_cbs, base_cbs;
  CBS_init(&eml_cbs, eml->data, eml->length);
  CBS_init(&base_cbs, base->data, base->length);

  CBS eml_local;
  if (!CBS_get_until_first(&eml_cbs, &eml_local, '@') ||
      !CBS_skip(&eml_cbs, 1)) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }
  CBS eml_domain = eml_cbs;

  // Reject subject emails with multiple '@'. This catches both
  // "a@b"@evil.example and a@b@evil.example.
  CBS unused;
  if (CBS_get_until_first(&eml_cbs, &unused, '@')) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  // Normalize absolute domain names by removing the trailing dot, if any, so
  // that "foo@example.com." cannot evade an excluded "example.com". This
  // matches the normalization in nc_dns() and nc_uri().
  if (ends_with_byte(&eml_domain, '.')) {
    uint8_t dot = 0;
    CBS_get_last_u8(&eml_domain, &dot);
  }

  // Reject subject emails with characters outside RFC 5321 atext in the
  // local-part (rejects quoted local-parts like "user"@example.com) or
  // invalid domain characters.
  if (!is_valid_rfc822_local_part(&eml_local) ||
      !is_valid_rfc822_domain(&eml_domain)) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  CBS base_local;
  int base_has_at = CBS_get_until_first(&base_cbs, &base_local, '@');

  if (base_has_at) {
    // "@example.com" is not a valid constraint per RFC 5280 Sec.4.2.1.10.
    if (CBS_len(&base_local) == 0) {
      return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
    }
    CBS_skip(&base_cbs, 1);  // skip past '@'
    CBS base_domain = base_cbs;

    // Reject constraints with multiple '@'.
    if (CBS_get_until_first(&base_cbs, &unused, '@')) {
      return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
    }
    if (ends_with_byte(&base_domain, '.')) {
      uint8_t dot = 0;
      CBS_get_last_u8(&base_domain, &dot);
    }
    if (!is_valid_rfc822_local_part(&base_local) ||
        !is_valid_rfc822_domain(&base_domain)) {
      return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
    }

    // For excluded subtrees, compare the local-part case-insensitively.
    // RFC 5321 and RFC 5322 conflict on case sensitivity; for security we
    // err on being more strict when checking exclusions.
    int local_match = excluding
        ? equal_case(&base_local, &eml_local)
        : CBS_mem_equal(&base_local, CBS_data(&eml_local),
                        CBS_len(&eml_local));
    if (!local_match) {
      return X509_V_ERR_PERMITTED_VIOLATION;
    }
    if (!equal_case(&base_domain, &eml_domain)) {
      return X509_V_ERR_PERMITTED_VIOLATION;
    }
    return X509_V_OK;
  }

  if (ends_with_byte(&base_cbs, '.')) {
    uint8_t dot = 0;
    CBS_get_last_u8(&base_cbs, &dot);
  }
  // A leading '.' is not part of the domain. It selects subdomains below.
  CBS base_domain = base_cbs;
  if (starts_with(&base_domain, '.')) {
    CBS_skip(&base_domain, 1);
  }
  if (!is_valid_rfc822_domain(&base_domain)) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  // Special case: initial '.' is RHS match
  if (starts_with(&base_cbs, '.')) {
    if (has_suffix_case(&eml_domain, &base_cbs)) {
      return X509_V_OK;
    }
    return X509_V_ERR_PERMITTED_VIOLATION;
  }

  // Domain-only constraint: case insensitive match
  if (!equal_case(&base_cbs, &eml_domain)) {
    return X509_V_ERR_PERMITTED_VIOLATION;
  }

  return X509_V_OK;
}

static int nc_uri(const ASN1_IA5STRING *uri, const ASN1_IA5STRING *base) {
  CBS uri_cbs, base_cbs;
  CBS_init(&uri_cbs, uri->data, uri->length);
  CBS_init(&base_cbs, base->data, base->length);

  // Check for foo:// and skip past it
  CBS scheme;
  uint8_t byte;
  if (!CBS_get_until_first(&uri_cbs, &scheme, ':') ||
      !CBS_skip(&uri_cbs, 1) ||  // Skip the colon
      !CBS_get_u8(&uri_cbs, &byte) || byte != '/' ||
      !CBS_get_u8(&uri_cbs, &byte) || byte != '/') {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  // RFC 5280 §4.2.1.10 specifies that URI name constraints "MUST be specified
  // as a fully qualified domain name". IPv6 literal URIs (e.g.
  // "https://[2001:db8::1]/") are not domain names, and matching them by string
  // comparison would be unreliable because IPv6 addresses have many equivalent
  // textual representations. Reject them as unsupported.
  if (starts_with(&uri_cbs, '[')) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  // RFC 3986 §3.2 defines authority = [userinfo "@"] host [":" port].
  // Certificate SAN URIs have no standards-defined use for userinfo. If present,
  // the '@' delimiter would cause the host extraction below to parse the
  // userinfo as the host, matching against attacker-chosen bytes instead of
  // the URI's actual host.
  for (size_t i = 0; i < CBS_len(&uri_cbs); i++) {
    uint8_t c = CBS_data(&uri_cbs)[i];
    if (c == '/' || c == '?' || c == '#') {
      break;
    }
    if (c == '@') {
      return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
    }
  }

  // Look for a port indicator as end of hostname first. Otherwise look for
  // trailing slash, or the end of the string.
  CBS host;
  if (!CBS_get_until_first(&uri_cbs, &host, ':') &&
      !CBS_get_until_first(&uri_cbs, &host, '/')) {
    host = uri_cbs;
  }

  if (CBS_len(&host) == 0) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  // Normalize absolute DNS names by removing the trailing dot, if any.
  // RFC 1034 §3.1 defines that a trailing dot denotes the DNS root; names with
  // and without it refer to the same host. This matches the normalization in
  // nc_dns().
  if (ends_with_byte(&host, '.')) {
    uint8_t unused;
    CBS_get_last_u8(&host, &unused);
  }
  if (ends_with_byte(&base_cbs, '.')) {
    uint8_t unused;
    CBS_get_last_u8(&base_cbs, &unused);
  }

  // RFC 5280 §4.2.1.10 requires the host to be a fully qualified domain name.
  // Validate that the host contains only characters valid in a DNS name
  // (RFC 1034 §3.5): letters, digits, hyphens, and dots. This rejects
  // percent-encoded hosts and any other non-FQDN syntax, preventing
  // equivalence bypasses (e.g., "b%61d.com" evading ".bad.com").
  if (CBS_len(&host) == 0) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }
  for (size_t i = 0; i < CBS_len(&host); i++) {
    uint8_t c = CBS_data(&host)[i];
    if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
          (c >= '0' && c <= '9') || c == '-' || c == '.')) {
      return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
    }
  }

  // Special case: initial '.' is RHS match
  if (starts_with(&base_cbs, '.')) {
    if (has_suffix_case(&host, &base_cbs)) {
      return X509_V_OK;
    }
    return X509_V_ERR_PERMITTED_VIOLATION;
  }

  if (!equal_case(&base_cbs, &host)) {
    return X509_V_ERR_PERMITTED_VIOLATION;
  }

  return X509_V_OK;
}

#define IPV4_ADDR_LEN 4
#define IPV4_CIDR_LEN (IPV4_ADDR_LEN * 2)
#define IPV6_ADDR_LEN 16
#define IPV6_CIDR_LEN (IPV6_ADDR_LEN * 2)

static int validate_ipv4_cidr_mask(const uint8_t *mask_ptr, size_t mask_len) {
  assert(mask_len == IPV4_ADDR_LEN);

  uint32_t mask = ((uint32_t)mask_ptr[0] << 24) |
                  ((uint32_t)mask_ptr[1] << 16) | ((uint32_t)mask_ptr[2] << 8) |
                  ((uint32_t)mask_ptr[3]);

  if (mask != 0 && ((~mask + 1) & ~mask)) {
    return 0;
  }

  return 1;
}

static int validate_ipv6_cidr_mask(const uint8_t *mask_ptr, size_t mask_len) {
  assert(mask_len == IPV6_ADDR_LEN);

  uint64_t mask_high =
      (((uint64_t)mask_ptr[0]) << 56) | ((uint64_t)mask_ptr[1] << 48) |
      ((uint64_t)mask_ptr[2] << 40) | ((uint64_t)mask_ptr[3] << 32) |
      ((uint64_t)mask_ptr[4] << 24) | ((uint64_t)mask_ptr[5] << 16) |
      ((uint64_t)mask_ptr[6] << 8) | ((uint64_t)mask_ptr[7]);

  uint64_t mask_low =
      (((uint64_t)mask_ptr[8]) << 56) | ((uint64_t)mask_ptr[9] << 48) |
      ((uint64_t)mask_ptr[10] << 40) | ((uint64_t)mask_ptr[11] << 32) |
      ((uint64_t)mask_ptr[12] << 24) | ((uint64_t)mask_ptr[13] << 16) |
      ((uint64_t)mask_ptr[14] << 8) | ((uint64_t)mask_ptr[15]);

  if(mask_high == 0) {
    // if the high bits are all 0, then low bits must be all 0.
    return mask_low == 0;
  }

  // Check that all the 1's are contiguous from left to right
  uint64_t inv_mask_high = ~mask_high;
  if ((inv_mask_high + 1) & inv_mask_high) {
    return 0;
  }

  // If there was one or more 0's then low has to be all zeros
  if(inv_mask_high) {
    return mask_low == 0;
  }

  // Otherwise low may be all zero's, and if not then the 1's must be contiguous
  // from left to right
  return (mask_low == 0 || ((~mask_low + 1) & ~mask_low) == 0);
}

int validate_cidr_mask(CBS *cidr_mask) {
  size_t mask_len = CBS_len(cidr_mask);
  switch (mask_len) {
    case IPV4_ADDR_LEN:
      return validate_ipv4_cidr_mask(CBS_data(cidr_mask), mask_len);
    case IPV6_ADDR_LEN:
      return validate_ipv6_cidr_mask(CBS_data(cidr_mask), mask_len);
    default:
      return 0;
  }
}

static int nc_ip(const ASN1_OCTET_STRING *ip, const ASN1_OCTET_STRING *base) {
  CBS ip_cbs, cidr_cbs, cidr_addr, cidr_mask;

  CBS_init(&ip_cbs, ip->data, ip->length);
  CBS_init(&cidr_cbs, base->data, base->length);

  size_t ip_len = CBS_len(&ip_cbs);
  size_t cidr_len = CBS_len(&cidr_cbs);

  // Next the IP length should be either the length of an IPv4 or IPv6 address.
  // Finally the CIDR length should either be the length of an IPv4 address+mask
  // or IPv6 address+mask.
  if (!((ip_len == IPV4_ADDR_LEN) || (ip_len == IPV6_ADDR_LEN)) ||
      !((cidr_len == IPV4_CIDR_LEN) || (cidr_len == IPV6_CIDR_LEN))) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  // Validate that the CIDR length is twice the size of the provided IP (address
  // + mask).
  if (ip_len * 2 != cidr_len) {
    return X509_V_ERR_PERMITTED_VIOLATION;
  }

  if (!CBS_get_bytes(&cidr_cbs, &cidr_addr, ip_len) ||
      !CBS_get_bytes(&cidr_cbs, &cidr_mask, ip_len) || CBS_len(&cidr_cbs) > 0) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  // Checking for wrong mask definition that are not valid CIDR prefixes.
  // For example: 255.0.255.0
  if (!validate_cidr_mask(&cidr_mask)) {
    return X509_V_ERR_UNSUPPORTED_NAME_SYNTAX;
  }

  uint8_t ip_byte = 0, cidr_addr_byte = 0, cidr_mask_byte = 0;

  for (size_t i = 0; i < ip_len; i++) {
    if (!CBS_get_u8(&ip_cbs, &ip_byte) ||
        !CBS_get_u8(&cidr_addr, &cidr_addr_byte) ||
        !CBS_get_u8(&cidr_mask, &cidr_mask_byte) ||
        ((ip_byte & cidr_mask_byte) != (cidr_addr_byte & cidr_mask_byte))) {
      return X509_V_ERR_PERMITTED_VIOLATION;
    }
  }

  return X509_V_OK;
}
