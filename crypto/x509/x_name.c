// Copyright (C) 1995-1998 Eric Young (eay@cryptsoft.com) All rights reserved.
// SPDX-License-Identifier: Apache-2.0

#include <assert.h>
#include <ctype.h>
#include <limits.h>
#include <string.h>

#include <openssl/asn1.h>
#include <openssl/asn1t.h>
#include <openssl/buf.h>
#include <openssl/err.h>
#include <openssl/mem.h>
#include <openssl/obj.h>
#include <openssl/stack.h>
#include <openssl/x509.h>

#include "../asn1/internal.h"
#include "../bytestring/internal.h"
#include "../internal.h"
#include "internal.h"


typedef STACK_OF(X509_NAME_ENTRY) STACK_OF_X509_NAME_ENTRY;
DEFINE_STACK_OF(STACK_OF_X509_NAME_ENTRY)

// Maximum length of X509_NAME: much larger than anything we should
// ever see in practice.

#define X509_NAME_MAX (1024 * 1024)

static int x509_name_ex_d2i(ASN1_VALUE **val, const unsigned char **in,
                            long len, const ASN1_ITEM *it, int tag, int aclass,
                            char opt, ASN1_TLC *ctx);

static int x509_name_ex_i2d(ASN1_VALUE **val, unsigned char **out,
                            const ASN1_ITEM *it, int tag, int aclass);
static int x509_name_ex_new(ASN1_VALUE **val, const ASN1_ITEM *it);
static void x509_name_ex_free(ASN1_VALUE **val, const ASN1_ITEM *it);

static int x509_name_encode(X509_NAME *a);
static int x509_name_canon(X509_NAME *a);
static int x509_name_canon_build(const X509_NAME *a, uint8_t **out_canon,
                                 int *out_len);
static int x509_name_canon_len(const X509_NAME *a, int *out_len);
static int asn1_string_canon(ASN1_STRING *out, ASN1_STRING *in);
static int i2d_name_canon(STACK_OF(STACK_OF_X509_NAME_ENTRY) *intname,
                          unsigned char **in);

ASN1_SEQUENCE(X509_NAME_ENTRY) = {
    ASN1_SIMPLE(X509_NAME_ENTRY, object, ASN1_OBJECT),
    ASN1_SIMPLE(X509_NAME_ENTRY, value, ASN1_PRINTABLE),
} ASN1_SEQUENCE_END(X509_NAME_ENTRY)

IMPLEMENT_ASN1_FUNCTIONS_const(X509_NAME_ENTRY)
IMPLEMENT_ASN1_DUP_FUNCTION_const(X509_NAME_ENTRY)

// For the "Name" type we need a SEQUENCE OF { SET OF X509_NAME_ENTRY } so
// declare two template wrappers for this

ASN1_ITEM_TEMPLATE(X509_NAME_ENTRIES) = ASN1_EX_TEMPLATE_TYPE(ASN1_TFLG_SET_OF,
                                                              0, RDNS,
                                                              X509_NAME_ENTRY)
ASN1_ITEM_TEMPLATE_END(X509_NAME_ENTRIES)

ASN1_ITEM_TEMPLATE(X509_NAME_INTERNAL) =
    ASN1_EX_TEMPLATE_TYPE(ASN1_TFLG_SEQUENCE_OF, 0, Name, X509_NAME_ENTRIES)
ASN1_ITEM_TEMPLATE_END(X509_NAME_INTERNAL)

// Normally that's where it would end: we'd have two nested STACK structures
// representing the ASN1. Unfortunately X509_NAME uses a completely different
// form and caches encodings so we have to process the internal form and
// convert to the external form.

static const ASN1_EXTERN_FUNCS x509_name_ff = {
    NULL,
    x509_name_ex_new,
    x509_name_ex_free,
    x509_name_ex_d2i,
    x509_name_ex_i2d,
    NULL,
};

IMPLEMENT_EXTERN_ASN1(X509_NAME, V_ASN1_SEQUENCE, x509_name_ff)

IMPLEMENT_ASN1_FUNCTIONS(X509_NAME)

IMPLEMENT_ASN1_DUP_FUNCTION(X509_NAME)

static int x509_name_ex_new(ASN1_VALUE **val, const ASN1_ITEM *it) {
  X509_NAME *ret = NULL;
  ret = OPENSSL_malloc(sizeof(X509_NAME));
  if (!ret) {
    goto memerr;
  }
  if ((ret->entries = sk_X509_NAME_ENTRY_new_null()) == NULL) {
    goto memerr;
  }
  if ((ret->bytes = BUF_MEM_new()) == NULL) {
    goto memerr;
  }
  ret->canon_enc = NULL;
  ret->canon_enclen = 0;
  ret->modified = 1;
  *val = (ASN1_VALUE *)ret;
  return 1;

memerr:
  if (ret) {
    if (ret->entries) {
      sk_X509_NAME_ENTRY_free(ret->entries);
    }
    OPENSSL_free(ret);
  }
  return 0;
}

static void x509_name_ex_free(ASN1_VALUE **pval, const ASN1_ITEM *it) {
  X509_NAME *a;
  if (!pval || !*pval) {
    return;
  }
  a = (X509_NAME *)*pval;

  BUF_MEM_free(a->bytes);
  sk_X509_NAME_ENTRY_pop_free(a->entries, X509_NAME_ENTRY_free);
  // Freeing requires exclusive access, which orders this read after any
  // concurrent |x509_name_get_canon| that published |canon_enc|.
  OPENSSL_free(a->canon_enc);
  OPENSSL_free(a);
  *pval = NULL;
}

static void local_sk_X509_NAME_ENTRY_free(STACK_OF(X509_NAME_ENTRY) *ne) {
  sk_X509_NAME_ENTRY_free(ne);
}

static void local_sk_X509_NAME_ENTRY_pop_free(STACK_OF(X509_NAME_ENTRY) *ne) {
  sk_X509_NAME_ENTRY_pop_free(ne, X509_NAME_ENTRY_free);
}

static int x509_name_ex_d2i(ASN1_VALUE **val, const unsigned char **in,
                            long len, const ASN1_ITEM *it, int tag, int aclass,
                            char opt, ASN1_TLC *ctx) {
  const unsigned char *p = *in, *q;
  STACK_OF(STACK_OF_X509_NAME_ENTRY) *intname = NULL;
  X509_NAME *nm = NULL;
  size_t i, j;
  int ret;
  STACK_OF(X509_NAME_ENTRY) *entries;
  X509_NAME_ENTRY *entry;
  // Bound the size of an X509_NAME we are willing to parse.
  if (len > X509_NAME_MAX) {
    len = X509_NAME_MAX;
  }
  q = p;

  // Get internal representation of Name
  ASN1_VALUE *intname_val = NULL;
  ret = ASN1_item_ex_d2i(&intname_val, &p, len,
                         ASN1_ITEM_rptr(X509_NAME_INTERNAL), tag, aclass, opt,
                         ctx);
  if (ret <= 0) {
    return ret;
  }
  intname = (STACK_OF(STACK_OF_X509_NAME_ENTRY) *)intname_val;

  if (*val) {
    x509_name_ex_free(val, NULL);
  }
  ASN1_VALUE *nm_val = NULL;
  if (!x509_name_ex_new(&nm_val, NULL)) {
    goto err;
  }
  nm = (X509_NAME *)nm_val;
  // We've decoded it: now cache encoding
  if (!BUF_MEM_grow(nm->bytes, p - q)) {
    goto err;
  }
  OPENSSL_memcpy(nm->bytes->data, q, p - q);

  // Convert internal representation to X509_NAME structure
  for (i = 0; i < sk_STACK_OF_X509_NAME_ENTRY_num(intname); i++) {
    entries = sk_STACK_OF_X509_NAME_ENTRY_value(intname, i);
    for (j = 0; j < sk_X509_NAME_ENTRY_num(entries); j++) {
      entry = sk_X509_NAME_ENTRY_value(entries, j);
      entry->set = (int)i;
      if (!sk_X509_NAME_ENTRY_push(nm->entries, entry)) {
        goto err;
      }
      (void)sk_X509_NAME_ENTRY_set(entries, j, NULL);
    }
  }
  // Check that the name can be canonicalized and record the length of its
  // canonical encoding, but leave building the encoding to
  // |x509_name_get_canon|, because most parsed names are never compared
  // byte-for-byte. Names |x509_name_canon_len| does not handle are
  // canonicalized now.
  int canon_ret = x509_name_canon_len(nm, &nm->canon_enclen);
  if (canon_ret == 0 || (canon_ret < 0 && !x509_name_canon(nm))) {
    goto err;
  }
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname, local_sk_X509_NAME_ENTRY_free);
  nm->modified = 0;
  *val = (ASN1_VALUE *)nm;
  *in = p;
  return ret;
err:
  X509_NAME_free(nm);
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname,
                                       local_sk_X509_NAME_ENTRY_pop_free);
  OPENSSL_PUT_ERROR(X509, ERR_R_ASN1_LIB);
  return 0;
}

static int x509_name_ex_i2d(ASN1_VALUE **val, unsigned char **out,
                            const ASN1_ITEM *it, int tag, int aclass) {
  X509_NAME *a = (X509_NAME *)*val;
  if (a->modified) {
    if (!x509_name_encode(a)) {
      return -1;
    }
    if (!x509_name_canon(a)) {
      // |x509_name_encode| cleared |modified|, but |canon_enc| and
      // |canon_enclen| are not valid. Leave the name marked modified so that
      // every later call retries and fails, rather than treating the name as
      // up to date (and, with |canon_enclen| zero, as the empty name).
      a->modified = 1;
      return -1;
    }
  }
  int ret = a->bytes->length;
  if (out != NULL) {
    OPENSSL_memcpy(*out, a->bytes->data, ret);
    *out += ret;
  }
  return ret;
}

static int x509_name_encode(X509_NAME *a) {
  int len;
  unsigned char *p;
  STACK_OF(X509_NAME_ENTRY) *entries = NULL;
  X509_NAME_ENTRY *entry;
  int set = -1;
  size_t i;
  STACK_OF(STACK_OF_X509_NAME_ENTRY) *intname =
      sk_STACK_OF_X509_NAME_ENTRY_new_null();
  if (!intname) {
    goto err;
  }
  for (i = 0; i < sk_X509_NAME_ENTRY_num(a->entries); i++) {
    entry = sk_X509_NAME_ENTRY_value(a->entries, i);
    if (entry->set != set) {
      entries = sk_X509_NAME_ENTRY_new_null();
      if (!entries) {
        goto err;
      }
      if (!sk_STACK_OF_X509_NAME_ENTRY_push(intname, entries)) {
        sk_X509_NAME_ENTRY_free(entries);
        goto err;
      }
      set = entry->set;
    }
    if (!sk_X509_NAME_ENTRY_push(entries, entry)) {
      goto err;
    }
  }
  ASN1_VALUE *intname_val = (ASN1_VALUE *)intname;
  len = ASN1_item_ex_i2d(&intname_val, NULL, ASN1_ITEM_rptr(X509_NAME_INTERNAL),
                         /*tag=*/-1, /*aclass=*/0);
  if (len <= 0) {
    goto err;
  }
  if (!BUF_MEM_grow(a->bytes, len)) {
    goto err;
  }
  p = (unsigned char *)a->bytes->data;
  if (ASN1_item_ex_i2d(&intname_val, &p, ASN1_ITEM_rptr(X509_NAME_INTERNAL),
                       /*tag=*/-1, /*aclass=*/0) <= 0) {
    goto err;
  }
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname, local_sk_X509_NAME_ENTRY_free);
  a->modified = 0;
  return 1;
err:
  sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname, local_sk_X509_NAME_ENTRY_free);
  return 0;
}

// This function generates the canonical encoding of the Name structure. In
// it all strings are converted to UTF8, leading, trailing and multiple
// spaces collapsed, converted to lower case and the leading SEQUENCE header
// removed. In future we could also normalize the UTF8 too. By doing this
// comparison of Name structures can be rapidly perfomed by just using
// OPENSSL_memcmp() of the canonical encoding. By omitting the leading SEQUENCE
// name constraints of type dirName can also be checked with a simple
// OPENSSL_memcmp().

static int x509_name_canon_build(const X509_NAME *a, uint8_t **out_canon,
                                 int *out_len) {
  unsigned char *p;
  STACK_OF(STACK_OF_X509_NAME_ENTRY) *intname = NULL;
  STACK_OF(X509_NAME_ENTRY) *entries = NULL;
  X509_NAME_ENTRY *entry, *tmpentry = NULL;
  uint8_t *canon = NULL;
  int set = -1, ret = 0, len;
  size_t i;

  // Special case: empty X509_NAME => null encoding
  if (sk_X509_NAME_ENTRY_num(a->entries) == 0) {
    *out_canon = NULL;
    *out_len = 0;
    return 1;
  }
  intname = sk_STACK_OF_X509_NAME_ENTRY_new_null();
  if (!intname) {
    goto err;
  }
  for (i = 0; i < sk_X509_NAME_ENTRY_num(a->entries); i++) {
    entry = sk_X509_NAME_ENTRY_value(a->entries, i);
    if (entry->set != set) {
      entries = sk_X509_NAME_ENTRY_new_null();
      if (!entries) {
        goto err;
      }
      if (!sk_STACK_OF_X509_NAME_ENTRY_push(intname, entries)) {
        sk_X509_NAME_ENTRY_free(entries);
        goto err;
      }
      set = entry->set;
    }
    tmpentry = X509_NAME_ENTRY_new();
    if (tmpentry == NULL) {
      goto err;
    }
    tmpentry->object = OBJ_dup(entry->object);
    if (!asn1_string_canon(tmpentry->value, entry->value)) {
      goto err;
    }
    if (!sk_X509_NAME_ENTRY_push(entries, tmpentry)) {
      goto err;
    }
    tmpentry = NULL;
  }

  // Finally generate encoding

  len = i2d_name_canon(intname, NULL);
  if (len < 0) {
    goto err;
  }

  canon = OPENSSL_malloc(len);
  if (canon == NULL) {
    goto err;
  }

  p = canon;
  if (i2d_name_canon(intname, &p) < 0) {
    goto err;
  }

  *out_canon = canon;
  *out_len = len;
  canon = NULL;
  ret = 1;

err:

  OPENSSL_free(canon);
  if (tmpentry) {
    X509_NAME_ENTRY_free(tmpentry);
  }
  if (intname) {
    sk_STACK_OF_X509_NAME_ENTRY_pop_free(intname,
                                         local_sk_X509_NAME_ENTRY_pop_free);
  }
  return ret;
}

// x509_name_canon recomputes |a|'s canonical encoding now. It replaces
// |canon_enc| with plain accesses, so the caller must have exclusive access to
// |a|. That holds while parsing, and when re-encoding a modified name, which
// already requires external synchronization.
static int x509_name_canon(X509_NAME *a) {
  OPENSSL_free(a->canon_enc);
  a->canon_enc = NULL;
  uint8_t *canon = NULL;
  int len = 0;
  if (!x509_name_canon_build(a, &canon, &len)) {
    return 0;
  }
  a->canon_enc = canon;
  a->canon_enclen = len;
  return 1;
}

// der_tlv_header_len returns the length of a DER tag and length header for
// contents of length |len|, with a one-byte tag.
static size_t der_tlv_header_len(size_t len) {
  size_t ret = 2;
  if (len >= 0x80) {
    for (; len > 0; len >>= 8) {
      ret++;
    }
  }
  return ret;
}

// x509_name_canon_value_len sets |*out_len| to the length of the contents of
// the string |asn1_string_canon| makes from |in|, without building it. It
// returns one on success, and zero, with the error |ASN1_STRING_to_UTF8| would
// report, if |in| cannot be canonicalized. It returns -1 if |in|'s type is not
// handled here, in which case the caller must use |asn1_string_canon|.
static int x509_name_canon_value_len(const ASN1_STRING *in, size_t *out_len) {
  int (*decode_func)(CBS *, uint32_t *) = NULL;
  int error = 0, reject_bom = 0;
  // These cases match |ASN1_MASK_CANON| and |ASN1_mbstring_ncopy|.
  switch (in->type) {
    case V_ASN1_UTF8STRING:
      decode_func = cbs_get_utf8;
      error = ASN1_R_INVALID_UTF8STRING;
      break;
    case V_ASN1_BMPSTRING:
      decode_func = cbs_get_ucs2_be;
      error = ASN1_R_INVALID_BMPSTRING;
      reject_bom = 1;
      break;
    case V_ASN1_UNIVERSALSTRING:
      decode_func = cbs_get_utf32_be;
      error = ASN1_R_INVALID_UNIVERSALSTRING;
      reject_bom = 1;
      break;
    case V_ASN1_PRINTABLESTRING:
    case V_ASN1_T61STRING:
    case V_ASN1_IA5STRING:
    case V_ASN1_VISIBLESTRING:
      decode_func = cbs_get_latin1;
      error = ERR_R_INTERNAL_ERROR;  // Latin-1 inputs are never invalid.
      break;
    case V_ASN1_NUMERICSTRING:
      // Not in |ASN1_MASK_CANON|, so copied unchanged.
      *out_len = (size_t)in->length;
      return 1;
    default:
      return -1;
  }

  // |asn1_string_canon| converts to UTF-8, removes leading and trailing
  // whitespace, collapses each internal run of whitespace to one space and
  // lowercases ASCII. Whitespace is ASCII, so counting the UTF-8 length of the
  // kept code points gives the same length.
  CBS cbs;
  CBS_init(&cbs, in->data, (size_t)in->length);
  size_t len = 0;
  int first = 1, have_char = 0, pending_space = 0;
  while (CBS_len(&cbs) != 0) {
    uint32_t c = 0;
    if (!decode_func(&cbs, &c)) {
      OPENSSL_PUT_ERROR(ASN1, error);
      return 0;
    }
    if (first && reject_bom && c == 0xfeff) {
      OPENSSL_PUT_ERROR(ASN1, ASN1_R_ILLEGAL_CHARACTERS);
      return 0;
    }
    first = 0;
    if (OPENSSL_isspace((int)c)) {
      pending_space = have_char;
      continue;
    }
    if (pending_space) {
      len++;
      pending_space = 0;
    }
    len += cbb_get_utf8_len(c);
    have_char = 1;
  }
  *out_len = len;
  return 1;
}

// x509_name_canon_len sets |*out_len| to the length of |a|'s canonical
// encoding (the output of |i2d_name_canon|), without building it. It returns
// one on success and zero if |a| cannot be canonicalized, with the same error
// as |x509_name_canon_build|. It returns -1 if |a| contains a value it does not
// handle, in which case the caller must use |x509_name_canon_build|.
static int x509_name_canon_len(const X509_NAME *a, int *out_len) {
  size_t total = 0, rdn_len = 0;
  int set = -1;
  for (size_t i = 0; i < sk_X509_NAME_ENTRY_num(a->entries); i++) {
    const X509_NAME_ENTRY *entry = sk_X509_NAME_ENTRY_value(a->entries, i);
    // Entries with the same |set| form one RDN, as in |x509_name_canon_build|.
    // Sorting a multi-valued RDN does not change its length.
    if (entry->set != set) {
      if (i > 0) {
        total += der_tlv_header_len(rdn_len) + rdn_len;
      }
      rdn_len = 0;
      set = entry->set;
    }
    const ASN1_OBJECT *obj = entry->object;
    if (obj == NULL || obj->data == NULL || obj->length <= 0) {
      return -1;
    }
    size_t value_len = 0;
    int ret = x509_name_canon_value_len(entry->value, &value_len);
    if (ret <= 0) {
      return ret;
    }
    // AttributeTypeAndValue ::= SEQUENCE { type OBJECT IDENTIFIER, value }
    size_t seq_len = der_tlv_header_len((size_t)obj->length) +
                     (size_t)obj->length + der_tlv_header_len(value_len) +
                     value_len;
    rdn_len += der_tlv_header_len(seq_len) + seq_len;
    if (rdn_len > INT_MAX) {
      return -1;
    }
  }
  if (sk_X509_NAME_ENTRY_num(a->entries) > 0) {
    total += der_tlv_header_len(rdn_len) + rdn_len;
  }
  if (total > INT_MAX) {
    return -1;
  }
  *out_len = (int)total;
  return 1;
}

// x509_name_get_canon builds the canonical encoding of an unmodified name on
// first use. Unmodified names are shared between threads (for example, the
// names of certificates in an |X509_STORE|), so the encoding is published as
// follows:
//
// - |canon_enclen| was set before |name| could be shared and does not change
//   while |name| is unmodified.
// - Each thread that finds |canon_enc| NULL builds a private copy, then
//   installs it with |CRYPTO_atomic_compare_exchange_ptr| (release). Exactly
//   one thread succeeds. Losers free their copy and use the winner's, which
//   the failed exchange returned with acquire ordering.
// - Readers load |canon_enc| with |CRYPTO_atomic_load_ptr| (acquire), so a
//   non-NULL value's bytes are fully visible.
// - The installed buffer is immutable and owned by |name|. It is replaced only
//   when a modified name is re-encoded, and freed in |X509_NAME_free|, both of
//   which require exclusive access.
//
// No thread waits for another, and a failed build (for example, a malloc
// failure) leaves |canon_enc| NULL so that a later call retries.
const uint8_t *x509_name_peek_canon(const X509_NAME *name) {
  static const uint8_t kEmpty[1] = {0};
  assert(!name->modified);
  if (name->canon_enclen == 0) {
    return kEmpty;
  }
  return CRYPTO_atomic_load_ptr(&name->canon_enc);
}

const uint8_t *x509_name_get_canon(const X509_NAME *name) {
  const uint8_t *canon = x509_name_peek_canon(name);
  if (canon != NULL) {
    return canon;
  }
  uint8_t *new_canon = NULL;
  int len = 0;
  if (!x509_name_canon_build(name, &new_canon, &len)) {
    return NULL;
  }
  if (len != name->canon_enclen) {
    // This can only happen if the caller mutated an entry in place.
    OPENSSL_free(new_canon);
    OPENSSL_PUT_ERROR(X509, ERR_R_INTERNAL_ERROR);
    return NULL;
  }
  void *expected = NULL;
  if (CRYPTO_atomic_compare_exchange_ptr((void **)&name->canon_enc, &expected,
                                         new_canon)) {
    return new_canon;
  }
  OPENSSL_free(new_canon);
  return expected;
}

// Bitmap of all the types of string that will be canonicalized.

#define ASN1_MASK_CANON                                            \
  (B_ASN1_UTF8STRING | B_ASN1_BMPSTRING | B_ASN1_UNIVERSALSTRING | \
   B_ASN1_PRINTABLESTRING | B_ASN1_T61STRING | B_ASN1_IA5STRING |  \
   B_ASN1_VISIBLESTRING)

static int asn1_string_canon(ASN1_STRING *out, ASN1_STRING *in) {
  unsigned char *to, *from;
  int len, i;

  // If type not in bitmask just copy string across
  if (!(ASN1_tag2bit(in->type) & ASN1_MASK_CANON)) {
    if (!ASN1_STRING_copy(out, in)) {
      return 0;
    }
    return 1;
  }

  out->type = V_ASN1_UTF8STRING;
  out->length = ASN1_STRING_to_UTF8(&out->data, in);
  if (out->length == -1) {
    return 0;
  }

  to = out->data;
  from = to;

  len = out->length;

  // Convert string in place to canonical form.

  // Ignore leading spaces
  while ((len > 0) && OPENSSL_isspace(*from)) {
    from++;
    len--;
  }

  to = from + len;

  // Ignore trailing spaces
  while ((len > 0) && OPENSSL_isspace(to[-1])) {
    to--;
    len--;
  }

  to = out->data;

  i = 0;
  while (i < len) {
    // Collapse multiple spaces
    if (OPENSSL_isspace(*from)) {
      // Copy one space across
      *to++ = ' ';
      // Ignore subsequent spaces. Note: don't need to check len here
      // because we know the last character is a non-space so we can't
      // overflow.
      do {
        from++;
        i++;
      } while (OPENSSL_isspace(*from));
    } else {
      *to++ = OPENSSL_tolower(*from);
      from++;
      i++;
    }
  }

  out->length = to - out->data;

  return 1;
}

static int i2d_name_canon(STACK_OF(STACK_OF_X509_NAME_ENTRY) *_intname,
                          unsigned char **in) {
  int len, ltmp;
  size_t i;
  ASN1_VALUE *v;
  STACK_OF(ASN1_VALUE) *intname = (STACK_OF(ASN1_VALUE) *)_intname;

  len = 0;
  for (i = 0; i < sk_ASN1_VALUE_num(intname); i++) {
    v = sk_ASN1_VALUE_value(intname, i);
    ltmp = ASN1_item_ex_i2d(&v, in, ASN1_ITEM_rptr(X509_NAME_ENTRIES),
                            /*tag=*/-1, /*aclass=*/0);
    if (ltmp < 0) {
      return ltmp;
    }
    len += ltmp;
  }
  return len;
}

int X509_NAME_set(X509_NAME **xn, X509_NAME *name) {
  if ((name = X509_NAME_dup(name)) == NULL) {
    return 0;
  }
  X509_NAME_free(*xn);
  *xn = name;
  return 1;
}

int X509_NAME_ENTRY_set(const X509_NAME_ENTRY *ne) { return ne->set; }

int X509_NAME_get0_der(X509_NAME *nm, const unsigned char **out_der,
                       size_t *out_der_len) {
  // Make sure encoding is valid
  if (i2d_X509_NAME(nm, NULL) <= 0) {
    return 0;
  }
  if (out_der != NULL) {
    *out_der = (unsigned char *)nm->bytes->data;
  }
  if (out_der_len != NULL) {
    *out_der_len = nm->bytes->length;
  }
  return 1;
}
