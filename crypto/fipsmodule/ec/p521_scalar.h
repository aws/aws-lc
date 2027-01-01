// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#ifndef OPENSSL_HEADER_EC_P521_SCALAR_H
#define OPENSSL_HEADER_EC_P521_SCALAR_H

#include "internal.h"

// Arithmetic modulo the order n of the NIST P-521 group, in Montgomery form
// with R = 2^576. On AArch64 the kernels are in asm/p521_scalar-armv8.pl;
// builds without assembly use the C versions below.
#if defined(OPENSSL_AARCH64) && defined(BORINGSSL_HAS_UINT128)
#define EC_P521_SCALAR_NO_CARRY

// No-carry Montgomery multiplication [BE23]. Inputs must be canonical;
// output is canonical and may alias either input. With B = 2^64 and modulus
// n, each CIOS round maintains T < a+n: (T+a*d+m*n)/B < a+n < 2*n < R, for
// d,m < B. Thus no extra overflow word is needed after a round. Inter-limb
// carries remain.
//
// [BE23] G. Botrel, Y. El Housni, "Faster Montgomery multiplication and
//        Multi-Scalar-Multiplication for SNARKs", TCHES 2023(3), 504-521,
//        https://doi.org/10.46586/tches.v2023.i3.504-521
#if defined(OPENSSL_NO_ASM)
static const BN_ULONG kNoCarryN521[9] = {
    0xbb6fb71e91386409, 0x3bb5c9b8899c47ae, 0x7fcc0148f709a5d0,
    0x51868783bf2f966b, 0xfffffffffffffffa, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff, 0x00000000000001ff};
static const BN_ULONG kNoCarryN521NegInv = 0x1d2f5ccd79a995c7;

// The two inner loops of each CIOS round are fused: A accumulates a*b[i]
// and C accumulates m*n, both as 128-bit sums, and no word above t[8] is
// kept. A has carried to the top of the round when t[8] = A + C is formed;
// that sum fits in a word by the bound above.
static void ec_mul_montgomery_n521(BN_ULONG out[9], const BN_ULONG a[9],
                                   const BN_ULONG b[9]) {
  BN_ULONG t[9] = {0};
  for (size_t i = 0; i < 9; i++) {
    uint128_t A = (uint128_t)a[0] * b[i] + t[0];
    const BN_ULONG m = (BN_ULONG)A * kNoCarryN521NegInv;
    uint128_t C = ((uint128_t)m * kNoCarryN521[0] + (BN_ULONG)A) >> 64;
    A >>= 64;
    for (size_t j = 1; j < 9; j++) {
      A += (uint128_t)a[j] * b[i] + t[j];
      C += (uint128_t)m * kNoCarryN521[j] + (BN_ULONG)A;
      t[j - 1] = (BN_ULONG)C;
      A >>= 64;
      C >>= 64;
    }
    t[8] = (BN_ULONG)C + (BN_ULONG)A;
  }
  // t < 2n: subtract n once.
  BN_ULONG reduced[9], borrow = 0;
  for (size_t i = 0; i < 9; i++) {
    reduced[i] = CRYPTO_subc_w(t[i], kNoCarryN521[i], borrow, &borrow);
  }
  const BN_ULONG mask = 0 - borrow;
  for (size_t i = 0; i < 9; i++) {
    out[i] = constant_time_select_w(mask, t[i], reduced[i]);
  }
}

#endif  // OPENSSL_NO_ASM
#endif  // OPENSSL_AARCH64 && BORINGSSL_HAS_UINT128

#endif  // OPENSSL_HEADER_EC_P521_SCALAR_H
