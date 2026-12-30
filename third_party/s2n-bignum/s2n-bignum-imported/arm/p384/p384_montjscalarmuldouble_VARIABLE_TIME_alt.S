// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-384, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[6], point[18], bscalar[6]; output res[18]
//
// extern void p384_montjscalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18],
//    const uint64_t bscalar[static 6]);
//
// Input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain, as for p384_montjscalarmul_alt.
// Thus, if priming indicates Montgomery form, x' = (2^384 * x) mod p_384
// etc., each point argument is a triple (x',y',z') representing the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-384, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 384-bit numbers
// (they are not reduced modulo n_384). If the result is the point at
// infinity, the output is guaranteed to represent it, i.e. to have its z
// coordinate zero.
//
// This function is NOT constant-time: its run time and its memory access
// pattern depend on all the inputs. It is intended for public data only,
// as in ECDSA signature verification.
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point, X3 = bscalar
// ----------------------------------------------------------------------------


#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)


        .text
        .balign 4

// Size of individual field elements and points

#define NUMSIZE 48
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in registers across the local subroutine calls

#define gtab x19
#define j x24
#define res x25

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition), zz2 and zz3 only
// there. Inside addchk the stack pointer is 16 lower because of the pushed
// return address, so it uses the "_c" versions, with the offsets adjusted.

#define ACC 0
#define TMP 144
#define TABENT 288
#define ZZ2 384
#define ZZ3 432

#define acc sp, #ACC
#define tmp sp, #TMP
#define tabent sp, #TABENT

#define acc_c sp, #(16+ACC)
#define tmp_c sp, #(16+TMP)
#define tabent_c sp, #(16+TABENT)
#define zz2_c sp, #(16+ZZ2)
#define zz3_c sp, #(16+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define jtab sp, #480
#define atab sp, #1632
#define prodz sp, #2400
#define invp sp, #2736
#define invz sp, #2784
#define invz2 sp, #2832
#define invz3 sp, #2880

// Copies of the scalars, zero-extended to 7 words, and their wNAF digits
// (one signed byte per digit, 385 digits each)

#define scalarq sp, #2928
#define scalarg sp, #2992
#define digq sp, #3056
#define digg sp, #3456

#define NSPACE 3856

S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt):
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument and point at the table of G multiples

        mov     res, x0

#if defined(__ELF__)
        adrp    gtab, S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table)
        add     gtab, gtab, :lo12:S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table)
#else
        adrp    gtab, S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table)@PAGE
        add     gtab, gtab, S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table)@PAGEOFF
#endif

// Copy bscalar to "scalarg", zero-extended to 7 words

        add     x15, scalarg
        ldp     x4, x5, [x3]
        stp     x4, x5, [x15]
        ldp     x4, x5, [x3, #16]
        stp     x4, x5, [x15, #16]
        ldp     x4, x5, [x3, #32]
        stp     x4, x5, [x15, #32]
        stp     xzr, xzr, [x15, #48]

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_384.

        ldp     x4, x5, [x2, #96]
        ldp     x6, x7, [x2, #112]
        ldp     x8, x9, [x2, #128]
        orr     x10, x4, x5
        orr     x11, x6, x7
        orr     x12, x8, x9
        orr     x10, x10, x11
        orr     x10, x10, x12
        cmp     x10, xzr

// Copy the scalar, or 0, to "scalarq", zero-extended to 7 words

        add     x15, scalarq
        ldp     x10, x11, [x1]
        csel    x10, x10, xzr, ne
        csel    x11, x11, xzr, ne
        stp     x10, x11, [x15]
        ldp     x10, x11, [x1, #16]
        csel    x10, x10, xzr, ne
        csel    x11, x11, xzr, ne
        stp     x10, x11, [x15, #16]
        ldp     x10, x11, [x1, #32]
        csel    x10, x10, xzr, ne
        csel    x11, x11, xzr, ne
        stp     x10, x11, [x15, #32]
        stp     xzr, xzr, [x15, #48]

// Set the first Jacobian table entry to the point, or to G with z = 1 in
// Montgomery form (2^384 mod p_384)

        add     x15, jtab
        ldp     x10, x11, [x2]
        ldp     x12, x13, [gtab]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15]
        ldp     x10, x11, [x2, #16]
        ldp     x12, x13, [gtab, #16]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15, #16]
        ldp     x10, x11, [x2, #32]
        ldp     x12, x13, [gtab, #32]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15, #32]
        ldp     x10, x11, [x2, #48]
        ldp     x12, x13, [gtab, #48]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15, #48]
        ldp     x10, x11, [x2, #64]
        ldp     x12, x13, [gtab, #64]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15, #64]
        ldp     x10, x11, [x2, #80]
        ldp     x12, x13, [gtab, #80]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15, #80]
        mov     x12, #0xffffffff00000001
        mov     x13, #0x00000000ffffffff
        mov     x14, #1
        csel    x4, x4, x12, ne
        csel    x5, x5, x13, ne
        csel    x6, x6, x14, ne
        csel    x7, x7, xzr, ne
        csel    x8, x8, xzr, ne
        csel    x9, x9, xzr, ne
        stp     x4, x5, [x15, #96]
        stp     x6, x7, [x15, #112]
        stp     x8, x9, [x15, #128]

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        add     x0, digq
        add     x1, scalarq
        mov     x2, #5
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

        add     x0, digg
        add     x1, scalarg
        mov     x2, #7
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_384, none of these additions is exceptional.

        add     x0, tmp
        add     x1, jtab
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)

        add     x0, jtab+JACSIZE*1
        add     x1, jtab
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        add     x0, jtab+JACSIZE*2
        add     x1, jtab+JACSIZE*1
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        add     x0, jtab+JACSIZE*3
        add     x1, jtab+JACSIZE*2
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        add     x0, jtab+JACSIZE*4
        add     x1, jtab+JACSIZE*3
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        add     x0, jtab+JACSIZE*5
        add     x1, jtab+JACSIZE*4
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        add     x0, jtab+JACSIZE*6
        add     x1, jtab+JACSIZE*5
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        add     x0, jtab+JACSIZE*7
        add     x1, jtab+JACSIZE*6
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        add     x0, prodz
        add     x1, jtab+2*NUMSIZE
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*1
        add     x1, prodz
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*2
        add     x1, prodz+NUMSIZE*1
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*3
        add     x1, prodz+NUMSIZE*2
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*4
        add     x1, prodz+NUMSIZE*3
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*5
        add     x1, prodz+NUMSIZE*4
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*6
        add     x1, prodz+NUMSIZE*5
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Invert the full product

        add     x0, invp
        add     x1, prodz+NUMSIZE*6
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p384)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert the table entry, x / z_k^2 and y / z_k^3.
// Finally convert the entry 0 the same way using invp = 1 / z_0.

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*5
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 7

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*7
        add     x1, jtab+JACSIZE*7
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*7+NUMSIZE
        add     x1, jtab+JACSIZE*7+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*4
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 6

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*6
        add     x1, jtab+JACSIZE*6
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*6+NUMSIZE
        add     x1, jtab+JACSIZE*6+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 5

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*5
        add     x1, jtab+JACSIZE*5
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*5+NUMSIZE
        add     x1, jtab+JACSIZE*5+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 4

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*4
        add     x1, jtab+JACSIZE*4
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*4+NUMSIZE
        add     x1, jtab+JACSIZE*4+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*1
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 3

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*3
        add     x1, jtab+JACSIZE*3
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*3+NUMSIZE
        add     x1, jtab+JACSIZE*3+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 2

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*2
        add     x1, jtab+JACSIZE*2
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*2+NUMSIZE
        add     x1, jtab+JACSIZE*2+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, jtab+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 1

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*1
        add     x1, jtab+JACSIZE*1
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*1+NUMSIZE
        add     x1, jtab+JACSIZE*1+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 0

        add     x0, invz2
        add     x1, invp
        add     x2, invp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab
        add     x1, jtab
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        add     x0, atab+NUMSIZE
        add     x1, jtab+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Initialize the accumulator to the point at infinity (all zeros)

        stp     xzr, xzr, [acc]
        stp     xzr, xzr, [acc+16]
        stp     xzr, xzr, [acc+32]
        stp     xzr, xzr, [acc+48]
        stp     xzr, xzr, [acc+64]
        stp     xzr, xzr, [acc+80]
        stp     xzr, xzr, [acc+96]
        stp     xzr, xzr, [acc+112]
        stp     xzr, xzr, [acc+128]

// Main loop over the digit positions from the top, j = 384, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions.

        mov     j, #384

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)

        add     x0, digq
        ldrsb   x1, [x0, j]
        cbz     x1, Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_skipq
        add     x0, atab
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_skipq:

        add     x0, digg
        ldrsb   x1, [x0, j]
        cbz     x1, Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_skipg
        mov     x0, gtab
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_skipg:

        subs    j, j, #1
        bcs     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop

// Copy the result to the output

        ldp     x0, x1, [acc]
        stp     x0, x1, [res]
        ldp     x0, x1, [acc+16]
        stp     x0, x1, [res, #16]
        ldp     x0, x1, [acc+32]
        stp     x0, x1, [res, #32]
        ldp     x0, x1, [acc+48]
        stp     x0, x1, [res, #48]
        ldp     x0, x1, [acc+64]
        stp     x0, x1, [res, #64]
        ldp     x0, x1, [acc+80]
        stp     x0, x1, [res, #80]
        ldp     x0, x1, [acc+96]
        stp     x0, x1, [res, #96]
        ldp     x0, x1, [acc+112]
        stp     x0, x1, [res, #112]
        ldp     x0, x1, [acc+128]
        stp     x0, x1, [res, #128]

// Restore stack and registers and return

        CFI_INC_SP(NSPACE)
        CFI_POP2(x25,x30)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^384. X0 points at the
// output, 385 signed bytes d_0, ..., d_384; X1 at k as 7 words, the top one
// zero; X2 is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode:
        CFI_START
        mov     x3, #1
        lsl     x4, x3, x2
        sub     x5, x2, #1
        lsl     x5, x3, x5
        sub     x6, x4, #1
        ldr     x7, [x1]
        and     x7, x7, x6
        mov     x8, xzr

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
        and     x9, x7, x5
        sub     x10, x7, x9, lsl #1
        lsr     x11, x7, #1
        tst     x7, #1
        csel    x10, x10, xzr, ne
        csel    x7, x9, x11, ne
        strb    w10, [x0, x8]
        add     x12, x8, x2
        lsr     x13, x12, #6
        ldr     x14, [x1, x13, lsl #3]
        lsr     x14, x14, x12
        and     x14, x14, #1
        neg     x14, x14
        and     x14, x14, x5
        add     x7, x7, x14
        add     x8, x8, #1
        cmp     x8, #385
        bne     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// X0 points at an affine table whose entry i (at X0 + 96 * i) is (2 * i + 1)
// times some point, X1 is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START
        CFI_PUSH1Z(x30)

// Point at the table entry, X0 + 96 * (|d| >> 1)

        cmp     x1, xzr
        cneg    x2, x1, mi
        lsr     x2, x2, #1
        add     x2, x2, x2, lsl #1
        add     x0, x0, x2, lsl #5

// Copy it to "tabent", with y replaced by p_384 - y if d < 0

        ldp     x2, x3, [x0]
        stp     x2, x3, [tabent_c]
        ldp     x2, x3, [x0, #16]
        stp     x2, x3, [tabent_c+16]
        ldp     x2, x3, [x0, #32]
        stp     x2, x3, [tabent_c+32]

        ldp     x2, x3, [x0, #48]
        ldp     x4, x5, [x0, #64]
        ldp     x6, x7, [x0, #80]
        mov     x8, #0x00000000ffffffff
        subs    x8, x8, x2
        mov     x9, #0xffffffff00000000
        sbcs    x9, x9, x3
        mov     x10, #0xfffffffffffffffe
        sbcs    x10, x10, x4
        mov     x13, #0xffffffffffffffff
        sbcs    x11, x13, x5
        sbcs    x12, x13, x6
        sbcs    x13, x13, x7
        cmp     x1, xzr
        csel    x2, x8, x2, mi
        csel    x3, x9, x3, mi
        csel    x4, x10, x4, mi
        csel    x5, x11, x5, mi
        csel    x6, x12, x6, mi
        csel    x7, x13, x7, mi
        stp     x2, x3, [tabent_c+48]
        stp     x4, x5, [tabent_c+64]
        stp     x6, x7, [tabent_c+80]

// Mixed addition tmp := acc + tabent

        add     x0, tmp_c
        add     x1, acc_c
        add     x2, tabent_c
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        ldp     x0, x1, [tmp_c+96]
        ldp     x2, x3, [tmp_c+112]
        ldp     x4, x5, [tmp_c+128]
        orr     x0, x0, x1
        orr     x2, x2, x3
        orr     x4, x4, x5
        orr     x0, x0, x2
        orr     x0, x0, x4
        cbnz    x0, Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        add     x0, zz2_c
        add     x1, acc_c+96
        add     x2, acc_c+96
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)
        add     x0, zz3_c
        add     x1, zz2_c
        add     x2, acc_c+96
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)
        add     x0, zz2_c
        add     x1, tabent_c+48
        add     x2, zz3_c
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        ldp     x0, x1, [zz2_c]
        ldp     x2, x3, [acc_c+48]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x4, x0, x1
        ldp     x0, x1, [zz2_c+16]
        ldp     x2, x3, [acc_c+64]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [zz2_c+32]
        ldp     x2, x3, [acc_c+80]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        cbnz    x4, Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        add     x0, acc_c
        add     x1, acc_c
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)
        b       Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
        ldp     x0, x1, [tmp_c]
        stp     x0, x1, [acc_c]
        ldp     x0, x1, [tmp_c+16]
        stp     x0, x1, [acc_c+16]
        ldp     x0, x1, [tmp_c+32]
        stp     x0, x1, [acc_c+32]
        ldp     x0, x1, [tmp_c+48]
        stp     x0, x1, [acc_c+48]
        ldp     x0, x1, [tmp_c+64]
        stp     x0, x1, [acc_c+64]
        ldp     x0, x1, [tmp_c+80]
        stp     x0, x1, [acc_c+80]
        ldp     x0, x1, [tmp_c+96]
        stp     x0, x1, [acc_c+96]
        ldp     x0, x1, [tmp_c+112]
        stp     x0, x1, [acc_c+112]
        ldp     x0, x1, [tmp_c+128]
        stp     x0, x1, [acc_c+128]
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_POP1Z(x30)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

// Local copies of the library subroutines p384_montjadd_alt,
// p384_montjdouble_alt, p384_montjmixadd_alt, bignum_montinv_p384 and
// bignum_montmul_p384_alt, in that order. They are the same
// instructions as the library code, so the proofs use the library
// theorems for them.

// Copy of p384_montjadd_alt

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd:
        CFI_START
        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,336,344)
        CFI_STACKSAVE2X(x21,x22,352,360)
        CFI_STACKSAVE2X(x23,x24,368,376)
        CFI_STACKSAVE2X(x25,x26,384,392)
        CFI_STACKSAVE2X(x27,x28,400,408)
        CFI_STACKSAVE2X(x29,x30,416,424)
        mov     x29, x1
        mov     x30, x2
        ldp     x3, x4, [x29, #96]
        ldp     x5, x6, [x29, #112]
        ldp     x1, x7, [x29, #128]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [x30, #96]
        ldp     x5, x6, [x30, #112]
        ldp     x1, x7, [x30, #128]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #240]
        stp     x4, x1, [sp, #256]
        stp     x5, x6, [sp, #272]
        ldp     x3, x4, [x30, #96]
        ldr     x5, [x29, #48]
        ldr     x6, [x29, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x30, #112]
        ldp     x1, x11, [x30, #128]
        ldr     x12, [x29, #64]
        ldr     x13, [x29, #72]
        ldr     x14, [x29, #80]
        ldr     x2, [x29, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #288]
        stp     x4, x5, [sp, #304]
        stp     x1, x2, [sp, #320]
        ldp     x3, x4, [x29, #96]
        ldr     x5, [x30, #48]
        ldr     x6, [x30, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x29, #112]
        ldp     x1, x11, [x29, #128]
        ldr     x12, [x30, #64]
        ldr     x13, [x30, #72]
        ldr     x14, [x30, #80]
        ldr     x2, [x30, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        stp     x1, x2, [sp, #80]
        ldp     x3, x4, [sp]
        ldr     x5, [x30]
        ldr     x6, [x30, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #16]
        ldp     x1, x11, [sp, #32]
        ldr     x12, [x30, #16]
        ldr     x13, [x30, #24]
        ldr     x14, [x30, #32]
        ldr     x2, [x30, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #96]
        stp     x4, x5, [sp, #112]
        stp     x1, x2, [sp, #128]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [x29]
        ldr     x6, [x29, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [x29, #16]
        ldr     x13, [x29, #24]
        ldr     x14, [x29, #32]
        ldr     x2, [x29, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x3, x4, [sp]
        ldr     x5, [sp, #48]
        ldr     x6, [sp, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #16]
        ldp     x1, x11, [sp, #32]
        ldr     x12, [sp, #64]
        ldr     x13, [sp, #72]
        ldr     x14, [sp, #80]
        ldr     x2, [sp, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        stp     x1, x2, [sp, #80]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [sp, #288]
        ldr     x6, [sp, #296]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [sp, #304]
        ldr     x13, [sp, #312]
        ldr     x14, [sp, #320]
        ldr     x2, [sp, #328]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #288]
        stp     x4, x5, [sp, #304]
        stp     x1, x2, [sp, #320]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [sp, #224]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #240]
        stp     x7, x8, [sp, #256]
        stp     x9, x10, [sp, #272]
        ldp     x5, x6, [sp, #48]
        ldp     x4, x3, [sp, #288]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #64]
        ldp     x4, x3, [sp, #304]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #80]
        ldp     x4, x3, [sp, #320]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #48]
        stp     x7, x8, [sp, #64]
        stp     x9, x10, [sp, #80]
        ldp     x3, x4, [sp, #240]
        ldp     x5, x6, [sp, #256]
        ldp     x1, x7, [sp, #272]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #144]
        stp     x4, x1, [sp, #160]
        stp     x5, x6, [sp, #176]
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x1, x7, [sp, #80]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [sp, #192]
        ldr     x6, [sp, #200]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [sp, #208]
        ldr     x13, [sp, #216]
        ldr     x14, [sp, #224]
        ldr     x2, [sp, #232]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [sp, #96]
        ldr     x6, [sp, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [sp, #112]
        ldr     x13, [sp, #120]
        ldr     x14, [sp, #128]
        ldr     x2, [sp, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #96]
        stp     x4, x5, [sp, #112]
        stp     x1, x2, [sp, #128]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #32]
        ldp     x4, x3, [sp, #224]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [sp, #224]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #144]
        stp     x7, x8, [sp, #160]
        stp     x9, x10, [sp, #176]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [x29, #96]
        ldr     x6, [x29, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [x29, #112]
        ldr     x13, [x29, #120]
        ldr     x14, [x29, #128]
        ldr     x2, [x29, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #240]
        stp     x4, x5, [sp, #256]
        stp     x1, x2, [sp, #272]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #96]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #32]
        ldp     x4, x3, [sp, #128]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        ldp     x5, x6, [sp, #192]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [sp, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [sp, #288]
        ldr     x6, [sp, #296]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [sp, #304]
        ldr     x13, [sp, #312]
        ldr     x14, [sp, #320]
        ldr     x2, [sp, #328]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #144]
        stp     x4, x5, [sp, #160]
        stp     x1, x2, [sp, #176]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [x30, #96]
        ldr     x6, [x30, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [x30, #112]
        ldr     x13, [x30, #120]
        ldr     x14, [x30, #128]
        ldr     x2, [x30, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #240]
        stp     x4, x5, [sp, #256]
        stp     x1, x2, [sp, #272]
        ldp     x3, x4, [sp, #48]
        ldr     x5, [sp, #192]
        ldr     x6, [sp, #200]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #64]
        ldp     x1, x11, [sp, #80]
        ldr     x12, [sp, #208]
        ldr     x13, [sp, #216]
        ldr     x14, [sp, #224]
        ldr     x2, [sp, #232]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x5, x6, [sp, #192]
        ldp     x4, x3, [sp, #144]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [sp, #160]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [sp, #176]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x24, x1, [x29, #96]
        ldp     x2, x3, [x29, #112]
        ldp     x4, x5, [x29, #128]
        orr     x20, x24, x1
        orr     x21, x2, x3
        orr     x22, x4, x5
        orr     x20, x20, x21
        orr     x20, x20, x22
        cmp     x20, xzr
        cset    x20, ne
        ldp     x6, x7, [x30, #96]
        ldp     x8, x9, [x30, #112]
        ldp     x10, x11, [x30, #128]
        orr     x21, x6, x7
        orr     x22, x8, x9
        orr     x23, x10, x11
        orr     x21, x21, x22
        orr     x21, x21, x23
        cmp     x21, xzr
        cset    x21, ne
        cmp     x21, x20
        ldp     x12, x13, [sp, #240]
        csel    x12, x24, x12, lo
        csel    x13, x1, x13, lo
        csel    x12, x6, x12, hi
        csel    x13, x7, x13, hi
        ldp     x14, x15, [sp, #256]
        csel    x14, x2, x14, lo
        csel    x15, x3, x15, lo
        csel    x14, x8, x14, hi
        csel    x15, x9, x15, hi
        ldp     x16, x17, [sp, #272]
        csel    x16, x4, x16, lo
        csel    x17, x5, x17, lo
        csel    x16, x10, x16, hi
        csel    x17, x11, x17, hi
        ldp     x20, x21, [x29]
        ldp     x24, x1, [sp]
        csel    x24, x20, x24, lo
        csel    x1, x21, x1, lo
        ldp     x20, x21, [x30]
        csel    x24, x20, x24, hi
        csel    x1, x21, x1, hi
        ldp     x20, x21, [x29, #16]
        ldp     x2, x3, [sp, #16]
        csel    x2, x20, x2, lo
        csel    x3, x21, x3, lo
        ldp     x20, x21, [x30, #16]
        csel    x2, x20, x2, hi
        csel    x3, x21, x3, hi
        ldp     x20, x21, [x29, #32]
        ldp     x4, x5, [sp, #32]
        csel    x4, x20, x4, lo
        csel    x5, x21, x5, lo
        ldp     x20, x21, [x30, #32]
        csel    x4, x20, x4, hi
        csel    x5, x21, x5, hi
        ldp     x20, x21, [x29, #48]
        ldp     x6, x7, [sp, #192]
        csel    x6, x20, x6, lo
        csel    x7, x21, x7, lo
        ldp     x20, x21, [x30, #48]
        csel    x6, x20, x6, hi
        csel    x7, x21, x7, hi
        ldp     x20, x21, [x29, #64]
        ldp     x8, x9, [sp, #208]
        csel    x8, x20, x8, lo
        csel    x9, x21, x9, lo
        ldp     x20, x21, [x30, #64]
        csel    x8, x20, x8, hi
        csel    x9, x21, x9, hi
        ldp     x20, x21, [x29, #80]
        ldp     x10, x11, [sp, #224]
        csel    x10, x20, x10, lo
        csel    x11, x21, x11, lo
        ldp     x20, x21, [x30, #80]
        csel    x10, x20, x10, hi
        csel    x11, x21, x11, hi
        stp     x24, x1, [x0]
        stp     x2, x3, [x0, #16]
        stp     x4, x5, [x0, #32]
        stp     x6, x7, [x0, #48]
        stp     x8, x9, [x0, #64]
        stp     x10, x11, [x0, #80]
        stp     x12, x13, [x0, #96]
        stp     x14, x15, [x0, #112]
        stp     x16, x17, [x0, #128]
        CFI_STACKLOAD2(x19,x20,336)
        CFI_STACKLOAD2(x21,x22,352)
        CFI_STACKLOAD2(x23,x24,368)
        CFI_STACKLOAD2(x25,x26,384)
        CFI_STACKLOAD2(x27,x28,400)
        CFI_STACKLOAD2(x29,x30,416)
        CFI_INC_SP(432)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

// Copy of p384_montjdouble_alt

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble:
        CFI_START
        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,336,344)
        CFI_STACKSAVE2X(x21,x22,352,360)
        CFI_STACKSAVE2X(x23,x24,368,376)
        CFI_STACKSAVE2X(x25,x26,384,392)
        CFI_STACKSAVE2X(x27,x28,400,408)
        CFI_STACKSAVE2X(x29,x30,416,424)
        mov     x29, x0
        mov     x30, x1
        ldp     x3, x4, [x30, #96]
        ldp     x5, x6, [x30, #112]
        ldp     x1, x7, [x30, #128]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x5, x6, [x30, #48]
        ldp     x4, x3, [x30, #96]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x30, #64]
        ldp     x4, x3, [x30, #112]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x30, #80]
        ldp     x4, x3, [x30, #128]
        adcs    x9, x9, x4
        adcs    x10, x10, x3
        adc     x3, xzr, xzr
        mov     x4, #0xffffffff
        cmp     x5, x4
        mov     x4, #0xffffffff00000000
        sbcs    xzr, x6, x4
        mov     x4, #0xfffffffffffffffe
        sbcs    xzr, x7, x4
        adcs    xzr, x8, xzr
        adcs    xzr, x9, xzr
        adcs    xzr, x10, xzr
        adcs    x3, x3, xzr
        csetm   x3, ne
        mov     x4, #0xffffffff
        and     x4, x4, x3
        subs    x5, x5, x4
        eor     x4, x4, x3
        sbcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        sbcs    x9, x9, x3
        sbc     x10, x10, x3
        stp     x5, x6, [sp, #48]
        stp     x7, x8, [sp, #64]
        stp     x9, x10, [sp, #80]
        ldp     x5, x6, [x30]
        ldp     x4, x3, [sp]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x30, #16]
        ldp     x4, x3, [sp, #16]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x30, #32]
        ldp     x4, x3, [sp, #32]
        adcs    x9, x9, x4
        adcs    x10, x10, x3
        csetm   x3, cs
        mov     x4, #0xffffffff
        and     x4, x4, x3
        subs    x5, x5, x4
        eor     x4, x4, x3
        sbcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        sbcs    x9, x9, x3
        sbc     x10, x10, x3
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        stp     x9, x10, [sp, #128]
        ldp     x5, x6, [x30]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x30, #16]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x30, #32]
        ldp     x4, x3, [sp, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #144]
        stp     x7, x8, [sp, #160]
        stp     x9, x10, [sp, #176]
        ldp     x3, x4, [x30, #48]
        ldp     x5, x6, [x30, #64]
        ldp     x1, x7, [x30, #80]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #192]
        stp     x4, x1, [sp, #208]
        stp     x5, x6, [sp, #224]
        ldp     x3, x4, [sp, #96]
        ldr     x5, [sp, #144]
        ldr     x6, [sp, #152]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #112]
        ldp     x1, x11, [sp, #128]
        ldr     x12, [sp, #160]
        ldr     x13, [sp, #168]
        ldr     x14, [sp, #176]
        ldr     x2, [sp, #184]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #240]
        stp     x4, x5, [sp, #256]
        stp     x1, x2, [sp, #272]
        ldp     x3, x4, [x30]
        ldr     x5, [sp, #192]
        ldr     x6, [sp, #200]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x30, #16]
        ldp     x1, x11, [x30, #32]
        ldr     x12, [sp, #208]
        ldr     x13, [sp, #216]
        ldr     x14, [sp, #224]
        ldr     x2, [sp, #232]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #144]
        stp     x4, x5, [sp, #160]
        stp     x1, x2, [sp, #176]
        ldp     x3, x4, [sp, #240]
        ldp     x5, x6, [sp, #256]
        ldp     x1, x7, [sp, #272]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #96]
        stp     x4, x1, [sp, #112]
        stp     x5, x6, [sp, #128]
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x1, x7, [sp, #80]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #288]
        stp     x4, x1, [sp, #304]
        stp     x5, x6, [sp, #320]
        ldp     x0, x1, [sp, #96]
        mov     x6, #0x00000000ffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #112]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #128]
        sbcs    x10, x13, x0
        sbc     x11, x13, x1
        mov     x12, 9
        mul     x0, x12, x6
        mul     x1, x12, x7
        mul     x2, x12, x8
        mul     x3, x12, x9
        mul     x4, x12, x10
        mul     x5, x12, x11
        umulh   x6, x12, x6
        umulh   x7, x12, x7
        umulh   x8, x12, x8
        umulh   x9, x12, x9
        umulh   x10, x12, x10
        umulh   x12, x12, x11
        adds    x1, x1, x6
        adcs    x2, x2, x7
        adcs    x3, x3, x8
        adcs    x4, x4, x9
        adcs    x5, x5, x10
        mov     x6, #1
        adc     x6, x12, x6
        ldp     x8, x9, [sp, #144]
        ldp     x10, x11, [sp, #160]
        ldp     x12, x13, [sp, #176]
        mov     x14, 12
        mul     x15, x14, x8
        umulh   x8, x14, x8
        adds    x0, x0, x15
        mul     x15, x14, x9
        umulh   x9, x14, x9
        adcs    x1, x1, x15
        mul     x15, x14, x10
        umulh   x10, x14, x10
        adcs    x2, x2, x15
        mul     x15, x14, x11
        umulh   x11, x14, x11
        adcs    x3, x3, x15
        mul     x15, x14, x12
        umulh   x12, x14, x12
        adcs    x4, x4, x15
        mul     x15, x14, x13
        umulh   x13, x14, x13
        adcs    x5, x5, x15
        adc     x6, x6, xzr
        adds    x1, x1, x8
        adcs    x2, x2, x9
        adcs    x3, x3, x10
        adcs    x4, x4, x11
        adcs    x5, x5, x12
        adcs    x6, x6, x13
        lsl     x7, x6, #32
        subs    x8, x6, x7
        sbc     x7, x7, xzr
        adds    x0, x0, x8
        adcs    x1, x1, x7
        adcs    x2, x2, x6
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        csetm   x6, cc
        mov     x7, #0xffffffff
        and     x7, x7, x6
        adds    x0, x0, x7
        eor     x7, x7, x6
        adcs    x1, x1, x7
        mov     x7, #0xfffffffffffffffe
        and     x7, x7, x6
        adcs    x2, x2, x7
        adcs    x3, x3, x6
        adcs    x4, x4, x6
        adc     x5, x5, x6
        stp     x0, x1, [sp, #48]
        stp     x2, x3, [sp, #64]
        stp     x4, x5, [sp, #80]
        ldp     x5, x6, [sp, #288]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #304]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #320]
        ldp     x4, x3, [sp, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        stp     x9, x10, [sp, #128]
        ldp     x3, x4, [sp, #192]
        ldp     x5, x6, [sp, #208]
        ldp     x1, x7, [sp, #224]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [sp, #48]
        ldr     x5, [sp, #240]
        ldr     x6, [sp, #248]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #64]
        ldp     x1, x11, [sp, #80]
        ldr     x12, [sp, #256]
        ldr     x13, [sp, #264]
        ldr     x14, [sp, #272]
        ldr     x2, [sp, #280]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #288]
        stp     x4, x5, [sp, #304]
        stp     x1, x2, [sp, #320]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [sp, #224]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [x29, #96]
        stp     x7, x8, [x29, #112]
        stp     x9, x10, [x29, #128]
        ldp     x1, x2, [sp, #144]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        lsl     x0, x1, #2
        ldp     x7, x8, [sp, #48]
        subs    x0, x0, x7
        extr    x1, x2, x1, #62
        sbcs    x1, x1, x8
        ldp     x7, x8, [sp, #64]
        extr    x2, x3, x2, #62
        sbcs    x2, x2, x7
        extr    x3, x4, x3, #62
        sbcs    x3, x3, x8
        extr    x4, x5, x4, #62
        ldp     x7, x8, [sp, #80]
        sbcs    x4, x4, x7
        extr    x5, x6, x5, #62
        sbcs    x5, x5, x8
        lsr     x6, x6, #62
        adc     x6, x6, xzr
        lsl     x7, x6, #32
        subs    x8, x6, x7
        sbc     x7, x7, xzr
        adds    x0, x0, x8
        adcs    x1, x1, x7
        adcs    x2, x2, x6
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        csetm   x8, cc
        mov     x9, #0xffffffff
        and     x9, x9, x8
        adds    x0, x0, x9
        eor     x9, x9, x8
        adcs    x1, x1, x9
        mov     x9, #0xfffffffffffffffe
        and     x9, x9, x8
        adcs    x2, x2, x9
        adcs    x3, x3, x8
        adcs    x4, x4, x8
        adc     x5, x5, x8
        stp     x0, x1, [x29]
        stp     x2, x3, [x29, #16]
        stp     x4, x5, [x29, #32]
        ldp     x0, x1, [sp]
        mov     x6, #0x00000000ffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #16]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #32]
        sbcs    x10, x13, x0
        sbc     x11, x13, x1
        lsl     x0, x6, #3
        extr    x1, x7, x6, #61
        extr    x2, x8, x7, #61
        extr    x3, x9, x8, #61
        extr    x4, x10, x9, #61
        extr    x5, x11, x10, #61
        lsr     x6, x11, #61
        add     x6, x6, #1
        ldp     x8, x9, [sp, #288]
        ldp     x10, x11, [sp, #304]
        ldp     x12, x13, [sp, #320]
        mov     x14, 3
        mul     x15, x14, x8
        umulh   x8, x14, x8
        adds    x0, x0, x15
        mul     x15, x14, x9
        umulh   x9, x14, x9
        adcs    x1, x1, x15
        mul     x15, x14, x10
        umulh   x10, x14, x10
        adcs    x2, x2, x15
        mul     x15, x14, x11
        umulh   x11, x14, x11
        adcs    x3, x3, x15
        mul     x15, x14, x12
        umulh   x12, x14, x12
        adcs    x4, x4, x15
        mul     x15, x14, x13
        umulh   x13, x14, x13
        adcs    x5, x5, x15
        adc     x6, x6, xzr
        adds    x1, x1, x8
        adcs    x2, x2, x9
        adcs    x3, x3, x10
        adcs    x4, x4, x11
        adcs    x5, x5, x12
        adcs    x6, x6, x13
        lsl     x7, x6, #32
        subs    x8, x6, x7
        sbc     x7, x7, xzr
        adds    x0, x0, x8
        adcs    x1, x1, x7
        adcs    x2, x2, x6
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        csetm   x6, cc
        mov     x7, #0xffffffff
        and     x7, x7, x6
        adds    x0, x0, x7
        eor     x7, x7, x6
        adcs    x1, x1, x7
        mov     x7, #0xfffffffffffffffe
        and     x7, x7, x6
        adcs    x2, x2, x7
        adcs    x3, x3, x6
        adcs    x4, x4, x6
        adc     x5, x5, x6
        stp     x0, x1, [x29, #48]
        stp     x2, x3, [x29, #64]
        stp     x4, x5, [x29, #80]
        CFI_STACKLOAD2(x19,x20,336)
        CFI_STACKLOAD2(x21,x22,352)
        CFI_STACKLOAD2(x23,x24,368)
        CFI_STACKLOAD2(x25,x26,384)
        CFI_STACKLOAD2(x27,x28,400)
        CFI_STACKLOAD2(x29,x30,416)
        CFI_INC_SP(432)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)

// Copy of p384_montjmixadd_alt

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjmixadd)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjmixadd:
        CFI_START
        CFI_DEC_SP(384)
        CFI_STACKSAVE2X(x19,x20,288,296)
        CFI_STACKSAVE2X(x21,x22,304,312)
        CFI_STACKSAVE2X(x23,x24,320,328)
        CFI_STACKSAVE2X(x25,x26,336,344)
        CFI_STACKSAVE2X(x27,x28,352,360)
        CFI_STACKSAVE2X(x29,x30,368,376)
        mov     x29, x1
        mov     x30, x2
        ldp     x3, x4, [x29, #96]
        ldp     x5, x6, [x29, #112]
        ldp     x1, x7, [x29, #128]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [x29, #96]
        ldr     x5, [x30, #48]
        ldr     x6, [x30, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x29, #112]
        ldp     x1, x11, [x29, #128]
        ldr     x12, [x30, #64]
        ldr     x13, [x30, #72]
        ldr     x14, [x30, #80]
        ldr     x2, [x30, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        stp     x1, x2, [sp, #80]
        ldp     x3, x4, [sp]
        ldr     x5, [x30]
        ldr     x6, [x30, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #16]
        ldp     x1, x11, [sp, #32]
        ldr     x12, [x30, #16]
        ldr     x13, [x30, #24]
        ldr     x14, [x30, #32]
        ldr     x2, [x30, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #96]
        stp     x4, x5, [sp, #112]
        stp     x1, x2, [sp, #128]
        ldp     x3, x4, [sp]
        ldr     x5, [sp, #48]
        ldr     x6, [sp, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #16]
        ldp     x1, x11, [sp, #32]
        ldr     x12, [sp, #64]
        ldr     x13, [sp, #72]
        ldr     x14, [sp, #80]
        ldr     x2, [sp, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        stp     x1, x2, [sp, #80]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [x29]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [x29, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [x29, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #240]
        stp     x7, x8, [sp, #256]
        stp     x9, x10, [sp, #272]
        ldp     x5, x6, [sp, #48]
        ldp     x4, x3, [x29, #48]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #64]
        ldp     x4, x3, [x29, #64]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #80]
        ldp     x4, x3, [x29, #80]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #48]
        stp     x7, x8, [sp, #64]
        stp     x9, x10, [sp, #80]
        ldp     x3, x4, [sp, #240]
        ldp     x5, x6, [sp, #256]
        ldp     x1, x7, [sp, #272]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #144]
        stp     x4, x1, [sp, #160]
        stp     x5, x6, [sp, #176]
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x1, x7, [sp, #80]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [x29]
        ldr     x6, [x29, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [x29, #16]
        ldr     x13, [x29, #24]
        ldr     x14, [x29, #32]
        ldr     x2, [x29, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [sp, #96]
        ldr     x6, [sp, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [sp, #112]
        ldr     x13, [sp, #120]
        ldr     x14, [sp, #128]
        ldr     x2, [sp, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #96]
        stp     x4, x5, [sp, #112]
        stp     x1, x2, [sp, #128]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #32]
        ldp     x4, x3, [sp, #224]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [sp, #224]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #144]
        stp     x7, x8, [sp, #160]
        stp     x9, x10, [sp, #176]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [x29, #96]
        ldr     x6, [x29, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [x29, #112]
        ldr     x13, [x29, #120]
        ldr     x14, [x29, #128]
        ldr     x2, [x29, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #240]
        stp     x4, x5, [sp, #256]
        stp     x1, x2, [sp, #272]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #96]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #32]
        ldp     x4, x3, [sp, #128]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        ldp     x5, x6, [sp, #192]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [sp, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [x29, #48]
        ldr     x6, [x29, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [x29, #64]
        ldr     x13, [x29, #72]
        ldr     x14, [x29, #80]
        ldr     x2, [x29, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #144]
        stp     x4, x5, [sp, #160]
        stp     x1, x2, [sp, #176]
        ldp     x3, x4, [sp, #48]
        ldr     x5, [sp, #192]
        ldr     x6, [sp, #200]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #64]
        ldp     x1, x11, [sp, #80]
        ldr     x12, [sp, #208]
        ldr     x13, [sp, #216]
        ldr     x14, [sp, #224]
        ldr     x2, [sp, #232]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x5, x6, [sp, #192]
        ldp     x4, x3, [sp, #144]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [sp, #160]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [sp, #176]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x24, x1, [x29, #96]
        ldp     x2, x3, [x29, #112]
        ldp     x4, x5, [x29, #128]
        orr     x6, x24, x1
        orr     x7, x2, x3
        orr     x8, x4, x5
        orr     x6, x6, x7
        orr     x6, x6, x8
        cmp     x6, xzr
        ldp     x24, x1, [sp]
        ldp     x19, x20, [x30]
        csel    x24, x24, x19, ne
        csel    x1, x1, x20, ne
        ldp     x2, x3, [sp, #16]
        ldp     x19, x20, [x30, #16]
        csel    x2, x2, x19, ne
        csel    x3, x3, x20, ne
        ldp     x4, x5, [sp, #32]
        ldp     x19, x20, [x30, #32]
        csel    x4, x4, x19, ne
        csel    x5, x5, x20, ne
        ldp     x6, x7, [sp, #192]
        ldp     x19, x20, [x30, #48]
        csel    x6, x6, x19, ne
        csel    x7, x7, x20, ne
        ldp     x8, x9, [sp, #208]
        ldp     x19, x20, [x30, #64]
        csel    x8, x8, x19, ne
        csel    x9, x9, x20, ne
        ldp     x10, x11, [sp, #224]
        ldp     x19, x20, [x30, #80]
        csel    x10, x10, x19, ne
        csel    x11, x11, x20, ne
        ldp     x12, x13, [sp, #240]
        mov     x19, #0xffffffff00000001
        mov     x20, #0x00000000ffffffff
        csel    x12, x12, x19, ne
        csel    x13, x13, x20, ne
        ldp     x14, x15, [sp, #256]
        mov     x19, #1
        csel    x14, x14, x19, ne
        csel    x15, x15, xzr, ne
        ldp     x16, x17, [sp, #272]
        csel    x16, x16, xzr, ne
        csel    x17, x17, xzr, ne
        stp     x24, x1, [x0]
        stp     x2, x3, [x0, #16]
        stp     x4, x5, [x0, #32]
        stp     x6, x7, [x0, #48]
        stp     x8, x9, [x0, #64]
        stp     x10, x11, [x0, #80]
        stp     x12, x13, [x0, #96]
        stp     x14, x15, [x0, #112]
        stp     x16, x17, [x0, #128]
        CFI_STACKLOAD2(x19,x20,288)
        CFI_STACKLOAD2(x21,x22,304)
        CFI_STACKLOAD2(x23,x24,320)
        CFI_STACKLOAD2(x25,x26,336)
        CFI_STACKLOAD2(x27,x28,352)
        CFI_STACKLOAD2(x29,x30,368)
        CFI_INC_SP(384)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjmixadd)

// Copy of bignum_montinv_p384

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p384:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_DEC_SP(256)
        mov     x20, x0
        mov     x10, #0x00000000ffffffff
        mov     x11, #0xffffffff00000000
        mov     x12, #0xfffffffffffffffe
        mov     x15, #0xffffffffffffffff
        stp     x10, x11, [sp]
        stp     x12, x15, [sp, #16]
        stp     x15, x15, [sp, #32]
        str     xzr, [sp, #48]
        ldp     x2, x3, [x1]
        subs    x10, x2, x10
        sbcs    x11, x3, x11
        ldp     x4, x5, [x1, #16]
        sbcs    x12, x4, x12
        sbcs    x13, x5, x15
        ldp     x6, x7, [x1, #32]
        sbcs    x14, x6, x15
        sbcs    x15, x7, x15
        csel    x2, x2, x10, cc
        csel    x3, x3, x11, cc
        csel    x4, x4, x12, cc
        csel    x5, x5, x13, cc
        csel    x6, x6, x14, cc
        csel    x7, x7, x15, cc
        stp     x2, x3, [sp, #64]
        stp     x4, x5, [sp, #80]
        stp     x6, x7, [sp, #96]
        str     xzr, [sp, #112]
        stp     xzr, xzr, [sp, #128]
        stp     xzr, xzr, [sp, #144]
        stp     xzr, xzr, [sp, #160]
        mov     x12, #0xfffff00000000000
        orr     x10, x12, #0x0000000000000800
        stp     xzr, x10, [sp, #192]
        mov     x11, #0x00000000000007ff
        orr     x11, x11, #0x0000100000000000
        stp     x11, x12, [sp, #208]
        mov     x12, #0x0000000000000800
        stp     x11, x12, [sp, #224]
        mov     x21, #15
        mov     x22, #1
        b       Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
        cmp     x10, xzr
        csetm   x14, mi
        cneg    x10, x10, mi
        cmp     x11, xzr
        csetm   x15, mi
        cneg    x11, x11, mi
        cmp     x12, xzr
        csetm   x16, mi
        cneg    x12, x12, mi
        cmp     x13, xzr
        csetm   x17, mi
        cneg    x13, x13, mi
        and     x0, x10, x14
        and     x1, x11, x15
        add     x9, x0, x1
        and     x0, x12, x16
        and     x1, x13, x17
        add     x19, x0, x1
        ldr     x7, [sp]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #64]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        adc     x2, x2, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x19, x0
        adc     x3, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x7, [sp, #8]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #72]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [sp]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [sp, #64]
        ldr     x7, [sp, #16]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #80]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [sp, #8]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [sp, #72]
        ldr     x7, [sp, #24]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #88]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [sp, #16]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [sp, #80]
        ldr     x7, [sp, #32]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #96]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [sp, #24]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [sp, #88]
        ldr     x7, [sp, #40]
        eor     x1, x7, x14
        ldr     x23, [sp, #48]
        eor     x2, x23, x14
        and     x2, x2, x10
        neg     x2, x2
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, x2, x1
        ldr     x8, [sp, #104]
        eor     x1, x8, x15
        ldr     x24, [sp, #112]
        eor     x0, x24, x15
        and     x0, x0, x11
        sub     x2, x2, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [sp, #32]
        extr    x4, x2, x4, #59
        str     x4, [sp, #40]
        asr     x2, x2, #59
        str     x2, [sp, #48]
        eor     x1, x7, x16
        eor     x4, x23, x16
        and     x4, x4, x12
        neg     x4, x4
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x5, x0
        adc     x4, x4, x1
        eor     x1, x8, x17
        eor     x0, x24, x17
        and     x0, x0, x13
        sub     x4, x4, x0
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        adc     x4, x4, x1
        extr    x6, x5, x6, #59
        str     x6, [sp, #96]
        extr    x5, x4, x5, #59
        str     x5, [sp, #104]
        asr     x4, x4, #59
        str     x4, [sp, #112]
        ldr     x7, [sp, #128]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #192]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #128]
        adc     x2, x2, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x19, x0
        adc     x3, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        str     x5, [sp, #192]
        adc     x3, x3, x1
        ldr     x7, [sp, #136]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #200]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #136]
        adc     x6, x6, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x3, x3, x0
        str     x3, [sp, #200]
        adc     x4, x4, x1
        ldr     x7, [sp, #144]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #208]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #144]
        adc     x5, x5, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x4, x4, x0
        str     x4, [sp, #208]
        adc     x2, x2, x1
        ldr     x7, [sp, #152]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #216]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        str     x5, [sp, #152]
        adc     x3, x3, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x2, x2, x0
        str     x2, [sp, #216]
        adc     x6, x6, x1
        ldr     x7, [sp, #160]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #224]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x3, x3, x0
        str     x3, [sp, #160]
        adc     x4, x4, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x6, x6, x0
        str     x6, [sp, #224]
        adc     x5, x5, x1
        ldr     x7, [sp, #168]
        eor     x1, x7, x14
        and     x2, x14, x10
        neg     x2, x2
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, x2, x1
        ldr     x8, [sp, #232]
        eor     x1, x8, x15
        and     x0, x15, x11
        sub     x2, x2, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #168]
        adc     x2, x2, x1
        str     x2, [sp, #176]
        eor     x1, x7, x16
        and     x4, x16, x12
        neg     x4, x4
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x5, x0
        adc     x4, x4, x1
        eor     x1, x8, x17
        and     x0, x17, x13
        sub     x4, x4, x0
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        str     x5, [sp, #232]
        adc     x4, x4, x1
        str     x4, [sp, #240]
        ldp     x0, x1, [sp, #128]
        ldp     x2, x3, [sp, #144]
        ldp     x4, x5, [sp, #160]
        ldr     x6, [sp, #176]
        mov     x7, #0xe000000000000000
        adds    x0, x0, x7
        mov     x8, #0x000000001fffffff
        adcs    x1, x1, x8
        mov     x9, #0xffffffffe0000000
        bic     x9, x9, #0x2000000000000000
        adcs    x2, x2, x9
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        mov     x7, #0x1fffffffffffffff
        adc     x6, x6, x7
        add     x0, x0, x0, lsl #32
        mov     x7, #0xffffffff00000001
        umulh   x7, x7, x0
        mov     x8, #0x00000000ffffffff
        mul     x9, x8, x0
        umulh   x8, x8, x0
        adds    x7, x7, x9
        adcs    x8, x8, x0
        cset    x9, cs
        adds    x6, x6, x0
        cset    x0, cs
        subs    x1, x1, x7
        sbcs    x2, x2, x8
        sbcs    x3, x3, x9
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x0, x0, xzr
        neg     x0, x0
        and     x7, x0, #0x00000000ffffffff
        and     x8, x0, #0xffffffff00000000
        and     x9, x0, #0xfffffffffffffffe
        subs    x1, x1, x7
        sbcs    x2, x2, x8
        sbcs    x3, x3, x9
        sbcs    x4, x4, x0
        sbcs    x5, x5, x0
        sbc     x6, x6, x0
        stp     x1, x2, [sp, #128]
        stp     x3, x4, [sp, #144]
        stp     x5, x6, [sp, #160]
        ldp     x0, x1, [sp, #192]
        ldp     x2, x3, [sp, #208]
        ldp     x4, x5, [sp, #224]
        ldr     x6, [sp, #240]
        mov     x7, #0xe000000000000000
        adds    x0, x0, x7
        mov     x8, #0x000000001fffffff
        adcs    x1, x1, x8
        mov     x9, #0xffffffffe0000000
        bic     x9, x9, #0x2000000000000000
        adcs    x2, x2, x9
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        mov     x7, #0x1fffffffffffffff
        adc     x6, x6, x7
        add     x0, x0, x0, lsl #32
        mov     x7, #0xffffffff00000001
        umulh   x7, x7, x0
        mov     x8, #0x00000000ffffffff
        mul     x9, x8, x0
        umulh   x8, x8, x0
        adds    x7, x7, x9
        adcs    x8, x8, x0
        cset    x9, cs
        adds    x6, x6, x0
        cset    x0, cs
        subs    x1, x1, x7
        sbcs    x2, x2, x8
        sbcs    x3, x3, x9
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x0, x0, xzr
        neg     x0, x0
        and     x7, x0, #0x00000000ffffffff
        and     x8, x0, #0xffffffff00000000
        and     x9, x0, #0xfffffffffffffffe
        subs    x1, x1, x7
        sbcs    x2, x2, x8
        sbcs    x3, x3, x9
        sbcs    x4, x4, x0
        sbcs    x5, x5, x0
        sbc     x6, x6, x0
        stp     x1, x2, [sp, #192]
        stp     x3, x4, [sp, #208]
        stp     x5, x6, [sp, #224]
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
        mov     x1, x22
        ldr     x2, [sp]
        ldr     x3, [sp, #64]
        and     x4, x2, #0xfffff
        orr     x4, x4, #0xfffffe0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        asr     x5, x5, #1
        add     x8, x4, #0x100, lsl #12
        sbfx    x8, x8, #21, #21
        mov     x11, #0x100000
        add     x11, x11, x11, lsl #21
        add     x9, x4, x11
        asr     x9, x9, #42
        add     x10, x5, #0x100, lsl #12
        sbfx    x10, x10, #21, #21
        add     x11, x5, x11
        asr     x11, x11, #42
        mul     x6, x8, x2
        mul     x7, x9, x3
        mul     x2, x10, x2
        mul     x3, x11, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        and     x4, x2, #0xfffff
        orr     x4, x4, #0xfffffe0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        asr     x5, x5, #1
        add     x12, x4, #0x100, lsl #12
        sbfx    x12, x12, #21, #21
        mov     x15, #0x100000
        add     x15, x15, x15, lsl #21
        add     x13, x4, x15
        asr     x13, x13, #42
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #21, #21
        add     x15, x5, x15
        asr     x15, x15, #42
        mul     x6, x12, x2
        mul     x7, x13, x3
        mul     x2, x14, x2
        mul     x3, x15, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        and     x4, x2, #0xfffff
        orr     x4, x4, #0xfffffe0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        mul     x2, x12, x8
        mul     x3, x12, x9
        mul     x6, x14, x8
        mul     x7, x14, x9
        madd    x8, x13, x10, x2
        madd    x9, x13, x11, x3
        madd    x16, x15, x10, x6
        madd    x17, x15, x11, x7
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        asr     x5, x5, #1
        add     x12, x4, #0x100, lsl #12
        sbfx    x12, x12, #22, #21
        mov     x15, #0x100000
        add     x15, x15, x15, lsl #21
        add     x13, x4, x15
        asr     x13, x13, #43
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #22, #21
        add     x15, x5, x15
        asr     x15, x15, #43
        mneg    x2, x12, x8
        mneg    x3, x12, x9
        mneg    x4, x14, x8
        mneg    x5, x14, x9
        msub    x10, x13, x16, x2
        msub    x11, x13, x17, x3
        msub    x12, x15, x16, x4
        msub    x13, x15, x17, x5
        mov     x22, x1
        subs    x21, x21, #1
        bne     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop
        ldr     x0, [sp]
        ldr     x1, [sp, #64]
        mul     x0, x0, x10
        madd    x1, x1, x11, x0
        asr     x0, x1, #63
        cmp     x10, xzr
        csetm   x14, mi
        cneg    x10, x10, mi
        eor     x14, x14, x0
        cmp     x11, xzr
        csetm   x15, mi
        cneg    x11, x11, mi
        eor     x15, x15, x0
        cmp     x12, xzr
        csetm   x16, mi
        cneg    x12, x12, mi
        eor     x16, x16, x0
        cmp     x13, xzr
        csetm   x17, mi
        cneg    x13, x13, mi
        eor     x17, x17, x0
        and     x0, x10, x14
        and     x1, x11, x15
        add     x9, x0, x1
        ldr     x7, [sp, #128]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #192]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #128]
        adc     x2, x2, x1
        ldr     x7, [sp, #136]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #200]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #136]
        adc     x6, x6, x1
        ldr     x7, [sp, #144]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #208]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #144]
        adc     x5, x5, x1
        ldr     x7, [sp, #152]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #216]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        str     x5, [sp, #152]
        adc     x3, x3, x1
        ldr     x7, [sp, #160]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #224]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x3, x3, x0
        str     x3, [sp, #160]
        adc     x4, x4, x1
        ldr     x7, [sp, #168]
        eor     x1, x7, x14
        and     x2, x14, x10
        neg     x2, x2
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, x2, x1
        ldr     x8, [sp, #232]
        eor     x1, x8, x15
        and     x0, x15, x11
        sub     x2, x2, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #168]
        adc     x2, x2, x1
        str     x2, [sp, #176]
        ldp     x10, x0, [sp, #128]
        ldp     x1, x2, [sp, #144]
        ldp     x3, x4, [sp, #160]
        ldr     x5, [sp, #176]
        mov     x7, #0xe000000000000000
        adds    x10, x10, x7
        mov     x8, #0x000000001fffffff
        adcs    x0, x0, x8
        mov     x9, #0xffffffffe0000000
        bic     x9, x9, #0x2000000000000000
        adcs    x1, x1, x9
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        mov     x7, #0x1fffffffffffffff
        adc     x5, x5, x7
        add     x10, x10, x10, lsl #32
        mov     x7, #0xffffffff00000001
        umulh   x7, x7, x10
        mov     x8, #0x00000000ffffffff
        mul     x9, x8, x10
        umulh   x8, x8, x10
        adds    x7, x7, x9
        adcs    x8, x8, x10
        cset    x9, cs
        adds    x5, x5, x10
        cset    x10, cs
        subs    x0, x0, x7
        sbcs    x1, x1, x8
        sbcs    x2, x2, x9
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x10, x10, xzr
        neg     x10, x10
        and     x7, x10, #0x00000000ffffffff
        and     x8, x10, #0xffffffff00000000
        and     x9, x10, #0xfffffffffffffffe
        subs    x0, x0, x7
        sbcs    x1, x1, x8
        sbcs    x2, x2, x9
        sbcs    x3, x3, x10
        sbcs    x4, x4, x10
        sbc     x5, x5, x10
        mov     x10, #0x00000000ffffffff
        subs    x10, x0, x10
        mov     x11, #0xffffffff00000000
        sbcs    x11, x1, x11
        mov     x12, #0xfffffffffffffffe
        sbcs    x12, x2, x12
        mov     x15, #0xffffffffffffffff
        sbcs    x13, x3, x15
        sbcs    x14, x4, x15
        sbcs    x15, x5, x15
        csel    x0, x0, x10, cc
        csel    x1, x1, x11, cc
        csel    x2, x2, x12, cc
        csel    x3, x3, x13, cc
        csel    x4, x4, x14, cc
        csel    x5, x5, x15, cc
        stp     x0, x1, [x20]
        stp     x2, x3, [x20, #16]
        stp     x4, x5, [x20, #32]
        CFI_INC_SP(256)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p384)

// Copy of bignum_montmul_p384_alt

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384:
        CFI_START
        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        ldp     x3, x4, [x1]
        ldr     x5, [x2]
        ldr     x6, [x2, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x1, #16]
        ldp     x1, x11, [x1, #32]
        ldr     x12, [x2, #16]
        ldr     x13, [x2, #24]
        ldr     x14, [x2, #32]
        ldr     x2, [x2, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x1, x2, [x0, #32]
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y, both in Montgomery form (6 little-endian
// words each), 3072 bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table), 3072
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

.balign 16
S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table):

// 1 * G

        .quad   0x3dd0756649c0b528, 0x20e378e2a0d6ce38
        .quad   0x879c3afc541b4d6e, 0x6454868459a30eff
        .quad   0x812ff723614ede2b, 0x4d3aadc2299e1513
        .quad   0x23043dad4b03a4fe, 0xa1bfa8bf7bb4a9ac
        .quad   0x8bade7562e83b050, 0xc6c3521968f4ffd9
        .quad   0xdd8002263969a840, 0x2b78abc25a15c5e9

// 3 * G

        .quad   0x05e4dbe6c1dc4073, 0xc54ea9fff04f779c
        .quad   0x6b2034e9a170ccf0, 0x3a48d732d51c6c3e
        .quad   0xe36f7e2d263aa470, 0xd283fe68e7c1c3ac
        .quad   0x7e284821c04ee157, 0x92d789a77ae0e36d
        .quad   0x132663c04ef67446, 0x68012d5ad2e1d0b4
        .quad   0xf6db68b15102b339, 0x465465fc983292af

// 5 * G

        .quad   0xbb595eba68f1f0df, 0xc185c0cbcc873466
        .quad   0x7f1eb1b5293c703b, 0x60db2cf5aacc05e6
        .quad   0xc676b987e2e8e4c6, 0xe1bb26b11d178ffb
        .quad   0x2b694ba07073fa21, 0x22c16e2e72f34566
        .quad   0x80b61b3101c35b99, 0x4b237faf982c0411
        .quad   0xe6c5944024de236d, 0x4db1c9d6e209e4a3

// 7 * G

        .quad   0xdf13b9d17d69222b, 0x4ce6415f874774b1
        .quad   0x731edcf8211faa95, 0x5f4215d1659753ed
        .quad   0xf893db589db2df55, 0x932c9f811c89025b
        .quad   0x0996b2207706a61e, 0x135349d5a8641c79
        .quad   0x65aad76f50130844, 0x0ff37c0401fff780
        .quad   0xf57f238e693b0706, 0xd90a16b6af6c9b3e

// 9 * G

        .quad   0x2f5d200e2353b92f, 0xe35d87293fd7e4f9
        .quad   0x26094833a96d745d, 0xdc351dc13cbfff3f
        .quad   0x26d464c6dad54d6a, 0x5cab1d1d53636c6a
        .quad   0xf2813072b18ec0b0, 0x3777e270d742aa2f
        .quad   0x27f061c7033ca7c2, 0xa6ecaccc68ead0d8
        .quad   0x7d9429f4ee69a754, 0xe770633431e8f5c6

// 11 * G

        .quad   0xc7708b19b68b8c7d, 0x4532077c44377aba
        .quad   0x0dcc67706cdad64f, 0x01b8bf56147b6602
        .quad   0xf8d89885f0561d79, 0x9c19e9fc7ba9c437
        .quad   0x764eb146bdc4ba25, 0x604fe46bac144b83
        .quad   0x3ce813298a77e780, 0x2e070f36fe9e682e
        .quad   0x41821d0c3a53287a, 0x9aa62f9f3533f918

// 13 * G

        .quad   0x9b7aeb7e75ccbdfb, 0xb25e28c5f6749a95
        .quad   0x8a7a8e4633b7d4ae, 0xdb5203a8d9c1bd56
        .quad   0xd2657265ed22df97, 0xb51c56e18cf23c94
        .quad   0xf4d394596c3d812d, 0xd8e88f1a87cae0c2
        .quad   0x789a2a48cf4d0fe3, 0xb7feac2dfec38d60
        .quad   0x81fdbd1c3b490ec3, 0x4617adb7cc6979e1

// 15 * G

        .quad   0x446ad8884709f4a9, 0x2b7210e2ec3dabd8
        .quad   0x83ccf19550e07b34, 0x59500917789b3075
        .quad   0x0fc01fd4eb085993, 0xfb62d26f4903026b
        .quad   0x2309cc9d6fe989bb, 0x61609cbd144bd586
        .quad   0x4b23d3a0de06610c, 0xdddc2866d898f470
        .quad   0x8733fc41400c5797, 0x5a68c6fed0bc2716

// 17 * G

        .quad   0x8903e1304b4a3cd0, 0x3ea4ea4c8ff1f43e
        .quad   0xe6fc3f2af655a10d, 0x7be3737d524ffefc
        .quad   0x9f6928555330455e, 0x524f166ee475ce70
        .quad   0x3fcc69cd6c12f055, 0x4e23b6ffd5b9c0da
        .quad   0x49ce6993336bf183, 0xf87d6d854a54504a
        .quad   0x25eb5df1b3c2677a, 0xac37986f55b164c9

// 19 * G

        .quad   0x82a2ed4abaa84c08, 0x22c4cc5f41a8c912
        .quad   0xca109c3b154aad5e, 0x23891298fc38538e
        .quad   0xb3b6639c539802ae, 0xfa0f1f450390d706
        .quad   0x46b78e5db0dc21d0, 0xa8c72d3cc3da2eac
        .quad   0x9170b3786ff2f643, 0x3f5a799bb67f30c3
        .quad   0x15d1dc778264b672, 0xa1d47b23e9577764

// 21 * G

        .quad   0x08265e510422ce2f, 0x88e0d496dd2f9e21
        .quad   0x30128aa06177f75d, 0x2e59ab62bd9ebe69
        .quad   0x1b1a0f6c5df0e537, 0xab16c626dac012b5
        .quad   0x8014214b008c5de7, 0xaa740a9e38f17bea
        .quad   0x262ebb498a149098, 0xb454111e8527cd59
        .quad   0x266ad15aacea5817, 0x21824f411353ccba

// 23 * G

        .quad   0xd1b4e74d12e3683b, 0x990ed20b569b8ef6
        .quad   0xb9d3dd25429c0a18, 0x1c75b8ab2a351783
        .quad   0x61e4ca2b905432f0, 0x80826a69eea8f224
        .quad   0x7fc33a6bec52abad, 0x0bcca3f0a65e4813
        .quad   0x7ad8a132a527cebe, 0xf0138950eaf22c7e
        .quad   0x282d2437566718c1, 0x9dfccb0de2212559

// 25 * G

        .quad   0x1e93722758ce3b83, 0xbb280dfa3cb3fb36
        .quad   0x57d0f3d2e2be174a, 0x9bd51b99208abe1e
        .quad   0x3809ab50de248024, 0xc29c6e2ca5bb7331
        .quad   0x9944fd2e61124f05, 0x83ccbc4e9009e391
        .quad   0x01628f059424a3cc, 0xd6a2f51dea8e4344
        .quad   0xda3e1a3d4cebc96e, 0x1fe6fb42e97809dc

// 27 * G

        .quad   0xa04482d2467d66e4, 0xcf1912934d78291d
        .quad   0x8e0d4168482396f9, 0x7228e2d5d18f14d0
        .quad   0x2f7e8d509c6a58fe, 0xe8ca780e373e5aec
        .quad   0x42aad1d61b68e9f8, 0x58a6d7f569e2f8f4
        .quad   0xd779adfe31da1bea, 0x7d26540638c85a85
        .quad   0x67e67195d44d3cdf, 0x17820a0bc5134ed7

// 29 * G

        .quad   0x019d6ac5d3021470, 0x25846b66780443d6
        .quad   0xce3c15ed55c97647, 0x3dc22d490e3feb0f
        .quad   0x2065b7cba7df26e4, 0xc8b00ae8187cea1f
        .quad   0x1a5284a0865dded3, 0x293c164920c83de2
        .quad   0xab178d26cce851b3, 0x8e6db10b404505fb
        .quad   0xf6f57e7190c82033, 0x1d2a1c015977f16c

// 31 * G

        .quad   0xa39c89317c8906a4, 0xb6e7ecdd9e821ee6
        .quad   0x2ecf8340f0df4fe6, 0xd42f7dc953c14965
        .quad   0x1afb51a3e3ba8285, 0x6c07c4040a3305d1
        .quad   0xdab83288127fc1da, 0xbc0a699b374c4b08
        .quad   0x402a9bab42eb20dd, 0xd7dd464f045a7a1c
        .quad   0x5b3d0d6d36beecc4, 0x475a3e756398a19d

// 33 * G

        .quad   0x61333a382fb3ba63, 0xdf330d9d5b943c86
        .quad   0xbbc7c7ee955ef3af, 0xda631fc160f09efb
        .quad   0x68af622641d5c400, 0xcc9e97a46c833e9d
        .quad   0x7fd73e8e3a625e76, 0x13bf6124c209e55e
        .quad   0x08467cea48b90b91, 0x8a416eb9bb6f0aba
        .quad   0x6fcc93a1b8c31072, 0xa7fd2b619057dad7

// 35 * G

        .quad   0x58a5b5433720ec9b, 0xbb3800d52d7c2fb4
        .quad   0x4a508620dde6bd0a, 0x65f16273a02583fd
        .quad   0x832bd8e34fc78523, 0xd6149f75e9417bc6
        .quad   0xfeb026e93deeb52a, 0x0ce18088a55e0956
        .quad   0x50018998988092a2, 0x22f19fab28f35eee
        .quad   0xac8a877f52ccd35c, 0xb13a8ad830e23f26

// 37 * G

        .quad   0x0202d57de44f61a3, 0x4027704bb5630ef2
        .quad   0xa129e2dff5b54a5d, 0xacb60a7597482b86
        .quad   0x9261ede87ef27114, 0x1eba28f3defc58b5
        .quad   0x6c91c0c98be5589e, 0x2f1643d514594bee
        .quad   0x2ea912435d2ca034, 0xb50649a894047d1f
        .quad   0x284fcbb5638ca337, 0xfa0e07b7fe85bf85

// 39 * G

        .quad   0x7d894f80506e0e42, 0xd984244a8e3d2c46
        .quad   0x6d7edf642b7f006f, 0x36a1cd6dde9b6230
        .quad   0xc9985040b76c0665, 0x587df4d6b89b1fc2
        .quad   0x4c0638476a71ae7a, 0x7b2b0ab3e8294747
        .quad   0x345c553ab53153b8, 0xb646e453436d9fe2
        .quad   0x1a95355f1cd60340, 0x2d7bc128074968fb

// 41 * G

        .quad   0xad148e87bca6d14c, 0x41dfd24d456a201e
        .quad   0x73a82933a80d68f3, 0x89746c8d852ca035
        .quad   0xe3bc778895fd71ae, 0x8764cd2cda92245d
        .quad   0xa2fe2c4782eb23e2, 0x5ac762e00f3c9d6e
        .quad   0x57860ce121646f31, 0xbdc9d6c34f9f589a
        .quad   0x679952c7d193272e, 0x82ea702eeb18f1c5

// 43 * G

        .quad   0x37fa935500846d44, 0x09112fc50578bc8c
        .quad   0xdad9f5b239c4943d, 0x7314f5f0416dbd86
        .quad   0x5cf095a901fefb56, 0x35178bad22dab393
        .quad   0xcf79fc1b36baf1a7, 0x1b7ee42d749e5498
        .quad   0xbce78aa9ede314bb, 0xaaf8e0f6bd0628df
        .quad   0xa974b09415cbf948, 0x8f3f1f63c9632b78

// 45 * G

        .quad   0xd4c411564fddda5b, 0xd4af65c673ad9112
        .quad   0xffe8e0bb39eb8f59, 0xb0040c0e8d6fcf13
        .quad   0x99e1c0c61f2bb599, 0x9c94c858b2ac3405
        .quad   0x8f8878d76eeed85d, 0x62b2f54351fcca3f
        .quad   0xeb3b44a9e5b56918, 0x16f96676b7234e93
        .quad   0x17477722bd2af19e, 0x42eb2979db83a485

// 47 * G

        .quad   0x6f888f7df0c668ca, 0x65c788785f0dc66c
        .quad   0xbfb185125f5b07a0, 0x780abff7d878acd0
        .quad   0x504f21b1570cf950, 0xea5b37c5da233371
        .quad   0x487ae8bd22437ed1, 0x9c701758249cf9b7
        .quad   0xf86562a898fb34ff, 0xdfeea1a265e0fc91
        .quad   0xeef006912e20fc23, 0xac9dfec7dfa72a8b

// 49 * G

        .quad   0xfa5c3aef697136c6, 0x8ea5af63a5ea6fb8
        .quad   0xa669156542e365a4, 0x47c56c115b6e3386
        .quad   0x1197832bcea03f56, 0x0b470bb250e4ea9e
        .quad   0x3113c74313b25712, 0x8d6c174ed2497d48
        .quad   0xfc4486ee49c9ebe8, 0x2487edd57f82bdd3
        .quad   0x771e64415b57be2f, 0x2d1cc518e28b2bdb

// 51 * G

        .quad   0x2c4ccac72070ac8d, 0x1947c0caec4a22b8
        .quad   0xa5e0fb598c5a78d9, 0x464ae8d241a84de7
        .quad   0x3dba16e9daaabc27, 0x16634a504f35cb3c
        .quad   0xadc18bf9b16ec84f, 0x324d067e7359dd35
        .quad   0xdaeac0c3570543f0, 0x0b2240003c887d36
        .quad   0xc69489e2373f1a0d, 0x518b047dcbaa0d97

// 53 * G

        .quad   0x3b1bddc6fbde49ef, 0xdaed7c268a0915cc
        .quad   0x0b0110610f0422a2, 0xcf485c74a7c54b16
        .quad   0x642ec4e615c3aae2, 0xa8ba8f10e0f383ea
        .quad   0x2a2054b495618501, 0xebec6442089efa8b
        .quad   0x5786a19a4e2fa83e, 0xd2c71ad139069963
        .quad   0xadc93d9a481765e2, 0xedf2e3eb7ecc9485

// 55 * G

        .quad   0xbcab5f60069f3367, 0xfd6622bc1718ec3c
        .quad   0xa4fb7867e3a142d6, 0x6078d8bf085faeb3
        .quad   0xfa5cbfda60f4554f, 0xb3fcd5d1690cd408
        .quad   0x4ebdee7d281f7884, 0x82af23aa180a63a7
        .quad   0x8de3107c3d079f61, 0x17c6b5cbbe2334f8
        .quad   0x6a91e73997d0fa06, 0x7460257314ceeed4

// 57 * G

        .quad   0xb14ba61cf97f865c, 0x73bae4c1694b8b0d
        .quad   0xa14967dfac4bbf62, 0x1e9dd1509bf446e0
        .quad   0xc052f3eb1c99ceef, 0x814d7fa07a78c189
        .quad   0xa101a483ab74b05d, 0x7788c258a1737b65
        .quad   0x0d60bab7e809a13c, 0x8f427bc473c81d5b
        .quad   0xd2e130552952c1fc, 0x0a823b9a4b26df63

// 59 * G

        .quad   0xaf467ce227bf64c9, 0xdfca6897f929974c
        .quad   0x64473b595c322738, 0x96a917cf1ed0e315
        .quad   0x3703435b0de64db9, 0x9ba039679267b646
        .quad   0xdf0c2aae3a522fbe, 0x41bdb741b335eff0
        .quad   0xaccf2edd7b059703, 0x6fb34b3028463cce
        .quad   0x96d9ba0bd9e3ca19, 0xff336f12504655c1

// 61 * G

        .quad   0x48da1fd3fc60a6e0, 0x54fb5a34222241e8
        .quad   0x6035e34f772ae080, 0x5ff77ff2332982d0
        .quad   0x2366467300fe51fd, 0xc93ea049ef6ba006
        .quad   0x6640f1177d381266, 0x394d32cd6ae9f4ac
        .quad   0xe6a7885370d303eb, 0x0dda19ffe5275767
        .quad   0xb0a6c77201466d23, 0xc4cc11451fc69829

// 63 * G

        .quad   0xc5c0e6d7aaed89c0, 0x6ce8ead6149a1896
        .quad   0x7a50f7458c949f8f, 0xcd7e35f76e2b71aa
        .quad   0xf6159e519a049f7a, 0x1c9bf0b0f1e52d1e
        .quad   0x3bb6c1f518202c80, 0x8d3a5f621ecd7b1a
        .quad   0x3bb034e888d17f19, 0xdc89bd4997d4048d
        .quad   0xf5af7b8e3735df22, 0x52bb3712a0a689e8
