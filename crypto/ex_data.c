// Copyright (C) 1995-1998 Eric Young (eay@cryptsoft.com)
// Copyright (c) 1998-2001 The OpenSSL Project.  All rights reserved.
// SPDX-License-Identifier: Apache-2.0

#include <openssl/ex_data.h>

#include <assert.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

#include <openssl/crypto.h>
#include <openssl/err.h>
#include <openssl/mem.h>
#include <openssl/stack.h>
#include <openssl/thread.h>

#include "internal.h"

#if defined(OPENSSL_C11_ATOMIC)
#include <stdalign.h>
#include <stdatomic.h>

#include <openssl/type_check.h>

OPENSSL_STATIC_ASSERT(alignof(uint32_t) == alignof(_Atomic uint32_t),
                      _Atomic_alters_the_alignment_of_num_funcs)
OPENSSL_STATIC_ASSERT(sizeof(uint32_t) == sizeof(_Atomic uint32_t),
                      _Atomic_alters_the_size_of_num_funcs)

// The release store publishes an appended entry. A reader that acquire-loads
// |num_funcs| may then follow the list that far without |lock|.
#define EX_DATA_LOAD_NUM_FUNCS(ex_data_class)                           \
  atomic_load_explicit((_Atomic uint32_t *)&(ex_data_class)->num_funcs, \
                       memory_order_acquire)
#define EX_DATA_STORE_NUM_FUNCS(ex_data_class, value)                    \
  atomic_store_explicit((_Atomic uint32_t *)&(ex_data_class)->num_funcs, \
                        (value), memory_order_release)
#else
static uint32_t ex_data_load_num_funcs(CRYPTO_EX_DATA_CLASS *ex_data_class) {
  CRYPTO_STATIC_MUTEX_lock_read(&ex_data_class->lock);
  uint32_t num_funcs = ex_data_class->num_funcs;
  CRYPTO_STATIC_MUTEX_unlock_read(&ex_data_class->lock);
  return num_funcs;
}

#define EX_DATA_LOAD_NUM_FUNCS(ex_data_class) \
  ex_data_load_num_funcs(ex_data_class)
#define EX_DATA_STORE_NUM_FUNCS(ex_data_class, value) \
  ((ex_data_class)->num_funcs = (value))
#endif

struct crypto_ex_data_func_st {
  long argl;   // Arbitary long
  void *argp;  // Arbitary void pointer
  CRYPTO_EX_free *free_func;
  // next is the following entry, or NULL. It may only be read for entries
  // counted by a load of |num_funcs|.
  CRYPTO_EX_DATA_FUNCS *next;
};

int CRYPTO_get_ex_new_index(CRYPTO_EX_DATA_CLASS *ex_data_class, int *out_index,
                            long argl, void *argp, CRYPTO_EX_free *free_func) {
  CRYPTO_EX_DATA_FUNCS *funcs = OPENSSL_malloc(sizeof(CRYPTO_EX_DATA_FUNCS));
  if (funcs == NULL) {
    return 0;
  }

  funcs->argl = argl;
  funcs->argp = argp;
  funcs->free_func = free_func;
  funcs->next = NULL;

  CRYPTO_STATIC_MUTEX_lock_write(&ex_data_class->lock);

  uint32_t num_funcs = ex_data_class->num_funcs;
  // The index must fit in |int|.
  if (num_funcs > (uint32_t)(INT_MAX - ex_data_class->num_reserved)) {
    OPENSSL_PUT_ERROR(CRYPTO, ERR_R_OVERFLOW);
    CRYPTO_STATIC_MUTEX_unlock_write(&ex_data_class->lock);
    OPENSSL_free(funcs);
    return 0;
  }

  if (ex_data_class->last == NULL) {
    assert(num_funcs == 0);
    ex_data_class->funcs = funcs;
  } else {
    ex_data_class->last->next = funcs;
  }
  ex_data_class->last = funcs;
  EX_DATA_STORE_NUM_FUNCS(ex_data_class, num_funcs + 1);

  CRYPTO_STATIC_MUTEX_unlock_write(&ex_data_class->lock);

  *out_index = (int)num_funcs + ex_data_class->num_reserved;
  return 1;
}

int CRYPTO_set_ex_data(CRYPTO_EX_DATA *ad, int index, void *val) {
  if (index < 0) {
    // A caller that can accidentally pass in an invalid index into this
    // function will hit an memory error if |index| happened to be valid, and
    // expected |val| to be of a different type.
    abort();
  }

  if (ad->sk == NULL) {
    ad->sk = sk_void_new_null();
    if (ad->sk == NULL) {
      return 0;
    }
  }

  // Add NULL values until the stack is long enough.
  for (size_t i = sk_void_num(ad->sk); i <= (size_t)index; i++) {
    if (!sk_void_push(ad->sk, NULL)) {
      return 0;
    }
  }

  sk_void_set(ad->sk, (size_t)index, val);
  return 1;
}

void *CRYPTO_get_ex_data(const CRYPTO_EX_DATA *ad, int idx) {
  if (ad->sk == NULL || idx < 0 || (size_t)idx >= sk_void_num(ad->sk)) {
    return NULL;
  }
  return sk_void_value(ad->sk, idx);
}

void CRYPTO_new_ex_data(CRYPTO_EX_DATA *ad) {
  ad->sk = NULL;
}

void CRYPTO_free_ex_data(CRYPTO_EX_DATA_CLASS *ex_data_class, void *obj,
                         CRYPTO_EX_DATA *ad) {
  if (ad->sk == NULL) {
    // Nothing to do.
    return;
  }

  uint32_t num_funcs = EX_DATA_LOAD_NUM_FUNCS(ex_data_class);
  // |CRYPTO_get_ex_new_index| will not allocate indices beyond |INT_MAX|.
  assert(num_funcs <= (uint32_t)(INT_MAX - ex_data_class->num_reserved));

  // |ex_data_class->funcs| and each |next| are read only after loading
  // |num_funcs|, and only for the entries it counts.
  CRYPTO_EX_DATA_FUNCS *const *funcs = &ex_data_class->funcs;
  for (uint32_t i = 0; i < num_funcs; i++) {
    if ((*funcs)->free_func != NULL) {
      int index = (int)i + ex_data_class->num_reserved;
      void *ptr = CRYPTO_get_ex_data(ad, index);
      (*funcs)->free_func(obj, ptr, ad, index, (*funcs)->argl,
                          (*funcs)->argp);
    }
    funcs = &(*funcs)->next;
  }

  sk_void_free(ad->sk);
  ad->sk = NULL;
}

void CRYPTO_cleanup_all_ex_data(void) {}
