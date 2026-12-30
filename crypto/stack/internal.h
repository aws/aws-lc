// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef OPENSSL_HEADER_CRYPTO_STACK_INTERNAL_H
#define OPENSSL_HEADER_CRYPTO_STACK_INTERNAL_H

#include <openssl/stack.h>

#if defined(__cplusplus)
extern "C" {
#endif


// OPENSSL_sk_insert_sorted inserts |p| into |sk|. If |sk| is sorted (see
// |OPENSSL_sk_is_sorted|), |p| is inserted after every element that compares
// equal to it, which is where a stable sort would place it, and |sk| remains
// sorted. This takes O(log n) comparisons. Otherwise, |p| is appended, as with
// |OPENSSL_sk_push|, and |sk| remains unsorted. It returns the new length of
// |sk| on success and zero on error.
//
// |call_cmp_func| is the |sk_*_call_cmp_func| function of the stack's type.
OPENSSL_EXPORT size_t OPENSSL_sk_insert_sorted(
    OPENSSL_STACK *sk, void *p, OPENSSL_sk_call_cmp_func call_cmp_func);


#if defined(__cplusplus)
}  // extern C
#endif

#endif  // OPENSSL_HEADER_CRYPTO_STACK_INTERNAL_H
