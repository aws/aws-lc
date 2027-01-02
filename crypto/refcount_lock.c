// Copyright (c) 2015, Google Inc.
// SPDX-License-Identifier: ISC

#include "internal.h"

#include <stdlib.h>

#include <openssl/type_check.h>


#if !defined(OPENSSL_C11_ATOMIC) && !defined(OPENSSL_WINDOWS_ATOMIC)

OPENSSL_STATIC_ASSERT((CRYPTO_refcount_t)-1 == CRYPTO_REFCOUNT_MAX,
                      CRYPTO_REFCOUNT_MAX_is_incorrect)

static struct CRYPTO_STATIC_MUTEX g_refcount_lock = CRYPTO_STATIC_MUTEX_INIT;

void CRYPTO_refcount_inc(CRYPTO_refcount_t *count) {
  CRYPTO_STATIC_MUTEX_lock_write(&g_refcount_lock);
  if (*count < CRYPTO_REFCOUNT_MAX) {
    (*count)++;
  }
  CRYPTO_STATIC_MUTEX_unlock_write(&g_refcount_lock);
}

int CRYPTO_refcount_dec_and_test_zero(CRYPTO_refcount_t *count) {
  int ret;

  CRYPTO_STATIC_MUTEX_lock_write(&g_refcount_lock);
  if (*count == 0) {
    abort();
  }
  if (*count < CRYPTO_REFCOUNT_MAX) {
    (*count)--;
  }
  ret = (*count == 0);
  CRYPTO_STATIC_MUTEX_unlock_write(&g_refcount_lock);

  return ret;
}

#if defined(__clang__) || \
    (defined(__GNUC__) &&    \
     (__GNUC__ > 4 || (__GNUC__ == 4 && __GNUC_MINOR__ >= 7)))
// GCC and Clang provide the __atomic builtins in every language mode, so use
// them even without C11 atomics. A lock here would be far slower: every
// |X509_NAME_cmp| loads two of these pointers, and all threads would contend
// on it.
void *CRYPTO_atomic_load_ptr(void *const *ptr) {
  return __atomic_load_n(ptr, __ATOMIC_ACQUIRE);
}

int CRYPTO_atomic_compare_exchange_ptr(void **ptr, void **expected,
                                       void *desired) {
  return __atomic_compare_exchange_n(ptr, expected, desired, /*weak=*/0,
                                     __ATOMIC_RELEASE, __ATOMIC_ACQUIRE);
}
#else
// Otherwise use a lock, separate from |g_refcount_lock| so that loads do not
// contend with reference count updates.
static struct CRYPTO_STATIC_MUTEX g_atomic_ptr_lock = CRYPTO_STATIC_MUTEX_INIT;

void *CRYPTO_atomic_load_ptr(void *const *ptr) {
  CRYPTO_STATIC_MUTEX_lock_read(&g_atomic_ptr_lock);
  void *ret = *ptr;
  CRYPTO_STATIC_MUTEX_unlock_read(&g_atomic_ptr_lock);
  return ret;
}

int CRYPTO_atomic_compare_exchange_ptr(void **ptr, void **expected,
                                       void *desired) {
  int ret;
  CRYPTO_STATIC_MUTEX_lock_write(&g_atomic_ptr_lock);
  if (*ptr == *expected) {
    *ptr = desired;
    ret = 1;
  } else {
    *expected = *ptr;
    ret = 0;
  }
  CRYPTO_STATIC_MUTEX_unlock_write(&g_atomic_ptr_lock);
  return ret;
}
#endif

#endif  // !OPENSSL_C11_ATOMIC && !OPENSSL_WINDOWS_ATOMICS
