// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <gtest/gtest.h>
#include <openssl/ec.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/mem.h>
#include <openssl/nid.h>
#include <openssl/x509.h>
#include <openssl/x509v3.h>

int alloc_count = 0;
size_t test_size = 0;
int free_count = 0;
int size_count = 0;
int realloc_count = 0;

// Number of further allocations that will succeed, or a negative value to let
// every allocation succeed. Used by |ScopedAllocBudget| to drive a library
// function into its out-of-memory paths.
static int allocs_left = -1;
static int fail_once_after = -1;

extern "C" {
  void *new_malloc_impl(size_t size, const char *file, int line);
  void new_free_impl(void *ptr, const char *file, int line);
  void *new_realloc_impl(void *ptr, size_t size, const char *file, int line);
}

static bool one_allocation_should_fail(void) {
  if (fail_once_after < 0) {
    return false;
  }
  if (fail_once_after == 0) {
    fail_once_after = -1;
    return true;
  }
  fail_once_after--;
  return false;
}

void *new_malloc_impl(size_t size, const char *file, int line) {
  if (one_allocation_should_fail()) {
    return nullptr;
  }
  if (allocs_left >= 0) {
    if (allocs_left == 0) {
      return nullptr;
    }
    allocs_left--;
  }
  alloc_count++;
  test_size = size;
  return malloc(size);
}

void new_free_impl(void *ptr, const char *file, int line) {
  free_count++;
  free(ptr);
}

void *new_realloc_impl(void *ptr, size_t size, const char *file, int line) {
  if (one_allocation_should_fail()) {
    return nullptr;
  }
  realloc_count++;
  return realloc(ptr, size);
}

// |CRYPTO_set_mem_functions| may only be called once per process, so every
// test in this binary installs the overrides through this helper, which
// performs the call on first use and reports the same result afterwards. This
// keeps the tests independent of the order they run in.
static int SetMemFunctionsOnce(void) {
  static const int ret =
      CRYPTO_set_mem_functions(new_malloc_impl, new_realloc_impl,
                               new_free_impl);
  return ret;
}

// Fails every |OPENSSL_malloc| after the first |budget| of them, for the
// lifetime of the object.
class ScopedAllocBudget {
 public:
  explicit ScopedAllocBudget(int budget) { allocs_left = budget; }
  ~ScopedAllocBudget() { allocs_left = -1; }
  ScopedAllocBudget(const ScopedAllocBudget &) = delete;
  ScopedAllocBudget &operator=(const ScopedAllocBudget &) = delete;
};

class ScopedAllocFailure {
 public:
  explicit ScopedAllocFailure(int after) { fail_once_after = after; }
  ~ScopedAllocFailure() { fail_once_after = -1; }
  bool triggered() const { return fail_once_after == -1; }
  ScopedAllocFailure(const ScopedAllocFailure &) = delete;
  ScopedAllocFailure &operator=(const ScopedAllocFailure &) = delete;
};

static bool AddSubjectEntry(X509 *cert, int nid, const char *value) {
  return X509_NAME_add_entry_by_NID(
             X509_get_subject_name(cert), nid, MBSTRING_ASC,
             reinterpret_cast<const uint8_t *>(value), -1, -1, 0) == 1;
}

static bool AddSubjectAltName(GENERAL_NAMES *names, int type,
                              const char *value) {
  bssl::UniquePtr<GENERAL_NAME> name(GENERAL_NAME_new());
  bssl::UniquePtr<ASN1_IA5STRING> str(ASN1_IA5STRING_new());
  if (!name || !str || !ASN1_STRING_set(str.get(), value, -1)) {
    return false;
  }
  GENERAL_NAME_set0_value(name.get(), type, str.release());
  if (!sk_GENERAL_NAME_push(names, name.get())) {
    return false;
  }
  name.release();
  return true;
}

static bssl::UniquePtr<X509> MakeSubjectAltNameMismatchCert(void) {
  bssl::UniquePtr<X509> cert(X509_new());
  bssl::UniquePtr<EC_KEY> ec_key(
      EC_KEY_new_by_curve_name(NID_X9_62_prime256v1));
  bssl::UniquePtr<EVP_PKEY> key(EVP_PKEY_new());
  bssl::UniquePtr<GENERAL_NAMES> names(sk_GENERAL_NAME_new_null());
  if (!cert || !ec_key || !key || !names || !EC_KEY_generate_key(ec_key.get()) ||
      !EVP_PKEY_set1_EC_KEY(key.get(), ec_key.get()) ||
      !X509_set_version(cert.get(), X509_VERSION_3) ||
      !ASN1_INTEGER_set(X509_get_serialNumber(cert.get()), 1) ||
      !X509_gmtime_adj(X509_getm_notBefore(cert.get()), -60) ||
      !X509_gmtime_adj(X509_getm_notAfter(cert.get()), 86400) ||
      !X509_set_pubkey(cert.get(), key.get()) ||
      !AddSubjectEntry(cert.get(), NID_commonName, "victim.example") ||
      !AddSubjectEntry(cert.get(), NID_pkcs9_emailAddress,
                       "victim@example.com") ||
      !X509_set_issuer_name(cert.get(), X509_get_subject_name(cert.get())) ||
      !AddSubjectAltName(names.get(), GEN_DNS, "other.example") ||
      !AddSubjectAltName(names.get(), GEN_EMAIL, "other@example.com") ||
      !X509_add1_ext_i2d(cert.get(), NID_subject_alt_name, names.get(),
                         /*crit=*/0, /*flags=*/0) ||
      !X509_sign(cert.get(), key.get(), EVP_sha256())) {
    return nullptr;
  }
  return cert;
}

static int VerifyHostname(X509_STORE *store, X509 *cert, int *out_error) {
  bssl::UniquePtr<X509_STORE_CTX> ctx(X509_STORE_CTX_new());
  if (!ctx || !X509_STORE_CTX_init(ctx.get(), store, cert, nullptr)) {
    return 0;
  }
  X509_VERIFY_PARAM *param = X509_STORE_CTX_get0_param(ctx.get());
  if (!X509_VERIFY_PARAM_set1_host(param, "victim.example", 0)) {
    return 0;
  }
  const int result = X509_verify_cert(ctx.get());
  if (out_error != nullptr) {
    *out_error = X509_STORE_CTX_get_error(ctx.get());
  }
  return result;
}

template <typename F>
static void ExpectNoSuccessOnAllocationFailure(const char *name, F check) {
  SCOPED_TRACE(name);
  const int before = alloc_count + realloc_count;
  ASSERT_EQ(0, check());
  const int allocations = alloc_count + realloc_count - before;
  ASSERT_GT(allocations, 0);

  for (int budget = 0; budget < allocations; budget++) {
    int result;
    bool triggered;
    {
      ScopedAllocFailure failure(budget);
      result = check();
      triggered = failure.triggered();
    }
    EXPECT_TRUE(triggered) << "allocation " << budget;
    EXPECT_NE(1, result) << "allocation " << budget;
    ERR_clear_error();
  }
}

TEST(X509Test, SubjectAltNameAllocationFailureDoesNotFallBack) {
  ASSERT_EQ(1, SetMemFunctionsOnce());
  bssl::UniquePtr<X509> cert = MakeSubjectAltNameMismatchCert();
  bssl::UniquePtr<X509_STORE> store(X509_STORE_new());
  ASSERT_TRUE(cert);
  ASSERT_TRUE(store);
  ASSERT_TRUE(X509_STORE_add_cert(store.get(), cert.get()));

  ExpectNoSuccessOnAllocationFailure("host", [&] {
    return X509_check_host(cert.get(), "victim.example", 0, 0, nullptr);
  });
  ExpectNoSuccessOnAllocationFailure("email", [&] {
    return X509_check_email(cert.get(), "victim@example.com", 0, 0);
  });

  int verify_error;
  ASSERT_EQ(0, VerifyHostname(store.get(), cert.get(), &verify_error));
  ASSERT_EQ(X509_V_ERR_HOSTNAME_MISMATCH, verify_error);
  ExpectNoSuccessOnAllocationFailure(
      "chain", [&] { return VerifyHostname(store.get(), cert.get(), nullptr); });
}

// This test is copy of |MemTest.BasicOverrides| in mem_test.cc.
// |MemTest.BasicOverrides| changed the |OPENSSL_malloc/free/realloc| by overriding related weak symbols.
// This test achieved the mem behavior change by calling |CRYPTO_set_mem_functions|.
TEST(MemTest, BasicMemSet) {
  // The FIPS build which runs the power on self tests can call a lot of functions
  // before this test. Therefore, all the expected counts are relative to the
  // starting point
  int starting_alloc = alloc_count;
  int starting_free = free_count;
  int starting_realloc = realloc_count;

  void *malloc_ptr = nullptr;
  // Check setup conditions
  ASSERT_EQ(starting_alloc, alloc_count);
  ASSERT_EQ(starting_free, free_count);
  ASSERT_EQ(starting_realloc, realloc_count);
  ASSERT_EQ(0, size_count);
  ASSERT_EQ(malloc_ptr, nullptr);

  // Call |CRYPTO_set_mem_functions| to override |OPENSSL_malloc/realloc/free|.
  ASSERT_EQ(1, SetMemFunctionsOnce());

  // Verify malloc calls |new_malloc_impl| and doesn't do anything else
  test_size = 10;
  malloc_ptr = OPENSSL_malloc(test_size);
  ASSERT_NE(malloc_ptr, nullptr);
  ASSERT_EQ(starting_alloc + 1, alloc_count);
  ASSERT_EQ(starting_free, free_count);
  ASSERT_EQ(starting_realloc, realloc_count);
  ASSERT_EQ(0, size_count);

  // Calling realloc with null actually calls |OPENSSL_malloc| which calls
  // |new_realloc_impl|
  void *null_realloc_ptr = nullptr;
  test_size = 200;
  void *realloc_ptr_1 = OPENSSL_realloc(null_realloc_ptr, test_size);
  ASSERT_NE(realloc_ptr_1, nullptr);
  ASSERT_EQ(starting_alloc + 2, alloc_count);
  ASSERT_EQ(starting_free, free_count);
  ASSERT_EQ(starting_realloc, realloc_count);
  ASSERT_EQ(0, size_count);
  ASSERT_EQ(nullptr, null_realloc_ptr);

  // Calling realloc with a not null pointer calls |new_realloc_impl|
  test_size = 300;
  void *realloc_ptr_2 = OPENSSL_realloc(malloc_ptr, test_size);
  ASSERT_EQ(starting_alloc + 2, alloc_count);
  ASSERT_EQ(starting_free, free_count);
  ASSERT_EQ(starting_realloc + 1, realloc_count);
  ASSERT_EQ(0, size_count);

  // Check |new_free_impl| calls our symbol as expected
  OPENSSL_free(realloc_ptr_1);
  ASSERT_EQ(starting_alloc + 2, alloc_count);
  ASSERT_EQ(starting_free + 1, free_count);
  ASSERT_EQ(starting_realloc + 1, realloc_count);
  ASSERT_EQ(0, size_count);
  OPENSSL_free(realloc_ptr_2);
}


TEST(ECTest, PointNewGroupDupFailure) {
  ASSERT_EQ(1, SetMemFunctionsOnce());

  // We support both mutable and static |EC_GROUP| objects. |EC_POINT_new|
  // therefore either deep copies or simply returns a reference to the argument
  // when generating the new |EC_POINT| object. Test that we don't crash if the
  // deep copy fails.

  // The static built-in groups are never copied, so use a mutable one.
  bssl::UniquePtr<EC_GROUP> group(
      EC_GROUP_new_by_curve_name_mutable(NID_X9_62_prime256v1));
  ASSERT_TRUE(group);

  // Sanity check: the call succeeds when allocation is unconstrained, and the
  // resulting point is usable.
  bssl::UniquePtr<EC_POINT> point(EC_POINT_new(group.get()));
  ASSERT_TRUE(point);
  EXPECT_TRUE(EC_POINT_is_at_infinity(group.get(), point.get()));
  point.reset();

  {
    // Fail the very first allocation, which is the |EC_POINT| itself.
    ScopedAllocBudget budget(0);
    EXPECT_FALSE(EC_POINT_new(group.get()));
  }

  {
    // Allow the |EC_POINT| allocation to succeed and fail the group copy that
    // follows it.
    ScopedAllocBudget budget(1);
    point.reset(EC_POINT_new(group.get()));
    EXPECT_FALSE(point);
  }

  // Allocation works again afterwards.
  point.reset(EC_POINT_new(group.get()));
  ASSERT_TRUE(point);
  EXPECT_TRUE(EC_POINT_is_at_infinity(group.get(), point.get()));
}
