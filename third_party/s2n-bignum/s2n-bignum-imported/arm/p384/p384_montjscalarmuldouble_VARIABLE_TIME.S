// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-384, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[6], point[18], bscalar[6]; output res[18]
//
// extern void p384_montjscalarmuldouble_VARIABLE_TIME
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18],
//    const uint64_t bscalar[static 6]);
//
// Input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain, as for p384_montjscalarmul.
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

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)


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

S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME):
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument and point at the table of G multiples

        mov     res, x0

#if defined(__ELF__)
        adrp    gtab, S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table)
        add     gtab, gtab, :lo12:S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table)
#else
        adrp    gtab, S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table)@PAGE
        add     gtab, gtab, S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table)@PAGEOFF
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
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_recode)

        add     x0, digg
        add     x1, scalarg
        mov     x2, #7
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_384, none of these additions is exceptional.

        add     x0, tmp
        add     x1, jtab
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)

        add     x0, jtab+JACSIZE*1
        add     x1, jtab
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        add     x0, jtab+JACSIZE*2
        add     x1, jtab+JACSIZE*1
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        add     x0, jtab+JACSIZE*3
        add     x1, jtab+JACSIZE*2
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        add     x0, jtab+JACSIZE*4
        add     x1, jtab+JACSIZE*3
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        add     x0, jtab+JACSIZE*5
        add     x1, jtab+JACSIZE*4
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        add     x0, jtab+JACSIZE*6
        add     x1, jtab+JACSIZE*5
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        add     x0, jtab+JACSIZE*7
        add     x1, jtab+JACSIZE*6
        add     x2, tmp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        add     x0, prodz
        add     x1, jtab+2*NUMSIZE
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*1
        add     x1, prodz
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*2
        add     x1, prodz+NUMSIZE*1
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*3
        add     x1, prodz+NUMSIZE*2
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*4
        add     x1, prodz+NUMSIZE*3
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*5
        add     x1, prodz+NUMSIZE*4
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*6
        add     x1, prodz+NUMSIZE*5
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Invert the full product

        add     x0, invp
        add     x1, prodz+NUMSIZE*6
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_p384)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert the table entry, x / z_k^2 and y / z_k^3.
// Finally convert the entry 0 the same way using invp = 1 / z_0.

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*5
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 7

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*7
        add     x1, jtab+JACSIZE*7
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*7+NUMSIZE
        add     x1, jtab+JACSIZE*7+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*4
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 6

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*6
        add     x1, jtab+JACSIZE*6
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*6+NUMSIZE
        add     x1, jtab+JACSIZE*6+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 5

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*5
        add     x1, jtab+JACSIZE*5
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*5+NUMSIZE
        add     x1, jtab+JACSIZE*5+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 4

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*4
        add     x1, jtab+JACSIZE*4
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*4+NUMSIZE
        add     x1, jtab+JACSIZE*4+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*1
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 3

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*3
        add     x1, jtab+JACSIZE*3
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*3+NUMSIZE
        add     x1, jtab+JACSIZE*3+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 2

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*2
        add     x1, jtab+JACSIZE*2
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*2+NUMSIZE
        add     x1, jtab+JACSIZE*2+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, jtab+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 1

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*1
        add     x1, jtab+JACSIZE*1
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+AFFSIZE*1+NUMSIZE
        add     x1, jtab+JACSIZE*1+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 0

        add     x0, invz2
        add     x1, invp
        add     x2, invp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invp
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab
        add     x1, jtab
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        add     x0, atab+NUMSIZE
        add     x1, jtab+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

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

Lp384_montjscalarmuldouble_VARIABLE_TIME_mainloop:
        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)

        add     x0, digq
        ldrsb   x1, [x0, j]
        cbz     x1, Lp384_montjscalarmuldouble_VARIABLE_TIME_skipq
        add     x0, atab
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk)
Lp384_montjscalarmuldouble_VARIABLE_TIME_skipq:

        add     x0, digg
        ldrsb   x1, [x0, j]
        cbz     x1, Lp384_montjscalarmuldouble_VARIABLE_TIME_skipg
        mov     x0, gtab
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk)
Lp384_montjscalarmuldouble_VARIABLE_TIME_skipg:

        subs    j, j, #1
        bcs     Lp384_montjscalarmuldouble_VARIABLE_TIME_mainloop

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

S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^384. X0 points at the
// output, 385 signed bytes d_0, ..., d_384; X1 at k as 7 words, the top one
// zero; X2 is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_recode)

Lp384_montjscalarmuldouble_VARIABLE_TIME_recode:
        CFI_START
        mov     x3, #1
        lsl     x4, x3, x2
        sub     x5, x2, #1
        lsl     x5, x3, x5
        sub     x6, x4, #1
        ldr     x7, [x1]
        and     x7, x7, x6
        mov     x8, xzr

Lp384_montjscalarmuldouble_VARIABLE_TIME_recode_loop:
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
        bne     Lp384_montjscalarmuldouble_VARIABLE_TIME_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// X0 points at an affine table whose entry i (at X0 + 96 * i) is (2 * i + 1)
// times some point, X1 is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk)

Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk:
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
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        ldp     x0, x1, [tmp_c+96]
        ldp     x2, x3, [tmp_c+112]
        ldp     x4, x5, [tmp_c+128]
        orr     x0, x0, x1
        orr     x2, x2, x3
        orr     x4, x4, x5
        orr     x0, x0, x2
        orr     x0, x0, x4
        cbnz    x0, Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        add     x0, zz2_c
        add     x1, acc_c+96
        add     x2, acc_c+96
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        add     x0, zz3_c
        add     x1, zz2_c
        add     x2, acc_c+96
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        add     x0, zz2_c
        add     x1, tabent_c+48
        add     x2, zz3_c
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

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
        cbnz    x4, Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_copy

        add     x0, acc_c
        add     x1, acc_c
        CFI_BL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)
        b       Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_end

Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_copy:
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
Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_end:
        CFI_POP1Z(x30)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk)

// Local copies of the library subroutines p384_montjadd,
// p384_montjdouble, p384_montjmixadd, bignum_montinv_p384 and
// bignum_montmul_p384, in that order. They are the same instructions as
// the library code, so the proofs use the library theorems for them.

// Copy of p384_montjadd

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_PUSH1Z(x27)
        CFI_DEC_SP(384)
        mov     x24, x0
        mov     x25, x1
        mov     x26, x2
        mov     x0, sp
        ldr     q1, [x25, #96]
        ldp     x9, x2, [x25, #96]
        ldr     q0, [x25, #96]
        ldp     x4, x6, [x25, #112]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [x25, #128]
        xtn     v30.2s, v0.2d
        ldr     q1, [x25, #128]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [x25, #128]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x15, x3, x17
        sbcs    x3, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [x0]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        stp     x15, x3, [x0, #16]
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [x0, #32]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        ldp     x9, x17, [x0, #16]
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [x0]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [x0, #32]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x9
        adcs    x1, x1, x17
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x11, x13, x1
        and     x13, x4, x9
        adcs    x5, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        stp     x11, x5, [x0]
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [x0, #16]
        adc     x17, x14, xzr
        stp     x2, x17, [x0, #32]
        ldr     q1, [x26, #96]
        ldp     x9, x2, [x26, #96]
        ldr     q0, [x26, #96]
        ldp     x4, x6, [x26, #112]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [x26, #128]
        xtn     v30.2s, v0.2d
        ldr     q1, [x26, #128]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [x26, #128]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x15, x3, x17
        sbcs    x3, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [sp, #240]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        stp     x15, x3, [sp, #256]
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [sp, #272]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        ldp     x9, x17, [sp, #256]
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [sp, #240]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [sp, #272]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x9
        adcs    x1, x1, x17
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x11, x13, x1
        and     x13, x4, x9
        adcs    x5, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        stp     x11, x5, [sp, #240]
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [sp, #256]
        adc     x17, x14, xzr
        stp     x2, x17, [sp, #272]
        stp     x23, x24, [sp, #0x150]
        ldr     q3, [x26, #96]
        ldr     q25, [x25, #48]
        ldp     x13, x23, [x25, #48]
        ldp     x3, x21, [x26, #96]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [x25, #80]
        ldp     x8, x24, [x26, #112]
        subs    x6, x3, x21
        ldr     q0, [x26, #128]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [x25, #64]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [x25, #80]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [x26, #128]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #288]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #304]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #320]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #288]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #304]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #320]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #288]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #304]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #320]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #288]
        ldp     x21, x12, [sp, #304]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #320]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #288]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #304]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #320]
        ldr     q3, [x25, #96]
        ldr     q25, [x26, #48]
        ldp     x13, x23, [x26, #48]
        ldp     x3, x21, [x25, #96]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [x26, #80]
        ldp     x8, x24, [x25, #112]
        subs    x6, x3, x21
        ldr     q0, [x25, #128]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [x26, #64]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [x26, #80]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [x25, #128]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #48]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #64]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #80]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #48]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #64]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #80]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #48]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #64]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #80]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #48]
        ldp     x21, x12, [sp, #64]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #80]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #48]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #64]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #80]
        mov     x1, sp
        ldr     q3, [x1]
        ldr     q25, [x26]
        ldp     x13, x23, [x26]
        ldp     x3, x21, [x1]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [x26, #32]
        ldp     x8, x24, [x1, #16]
        subs    x6, x3, x21
        ldr     q0, [x1, #32]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [x26, #16]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [x26, #32]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [x1, #32]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #96]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #112]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #128]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #96]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #112]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #128]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #96]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #112]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #128]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #96]
        ldp     x21, x12, [sp, #112]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #128]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #96]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #112]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #128]
        ldr     q3, [sp, #240]
        ldr     q25, [x25]
        ldp     x13, x23, [x25]
        ldp     x3, x21, [sp, #240]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [x25, #32]
        ldp     x8, x24, [sp, #256]
        subs    x6, x3, x21
        ldr     q0, [sp, #272]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [x25, #16]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [x25, #32]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #272]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #192]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #208]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #224]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #192]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #208]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #224]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #192]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #208]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #224]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #192]
        ldp     x21, x12, [sp, #208]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #224]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #192]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #208]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #224]
        mov     x1, sp
        ldr     q3, [x1]
        ldr     q25, [sp, #48]
        ldp     x13, x23, [sp, #48]
        ldp     x3, x21, [x1]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #80]
        ldp     x8, x24, [x1, #16]
        subs    x6, x3, x21
        ldr     q0, [x1, #32]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #64]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #80]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [x1, #32]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #48]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #64]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #80]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #48]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #64]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #80]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #48]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #64]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #80]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #48]
        ldp     x21, x12, [sp, #64]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #80]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #48]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #64]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #80]
        ldr     q3, [sp, #240]
        ldr     q25, [sp, #288]
        ldp     x13, x23, [sp, #288]
        ldp     x3, x21, [sp, #240]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #320]
        ldp     x8, x24, [sp, #256]
        subs    x6, x3, x21
        ldr     q0, [sp, #272]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #304]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #320]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #272]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #288]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #304]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #320]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #288]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #304]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #320]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #288]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #304]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #320]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #288]
        ldp     x21, x12, [sp, #304]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #320]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x2, x24, x11
        stp     x22, x5, [sp, #288]
        adcs    x11, x13, x23
        adcs    x12, x8, x23
        stp     x2, x11, [sp, #304]
        adc     x13, x15, x23
        stp     x12, x13, [sp, #320]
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
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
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
        sbcs    x7, x7, x2
        sbcs    x8, x8, x11
        ldp     x9, x10, [sp, #80]
        sbcs    x9, x9, x12
        sbcs    x10, x10, x13
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #48]
        stp     x7, x8, [sp, #64]
        stp     x9, x10, [sp, #80]
        ldr     q1, [sp, #240]
        ldp     x9, x2, [sp, #240]
        ldr     q0, [sp, #240]
        ldp     x4, x6, [sp, #256]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [sp, #272]
        xtn     v30.2s, v0.2d
        ldr     q1, [sp, #272]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [sp, #272]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x15, x3, x17
        sbcs    x3, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [sp, #144]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        stp     x15, x3, [sp, #160]
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [sp, #176]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        ldp     x9, x17, [sp, #160]
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [sp, #144]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [sp, #176]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x9
        adcs    x1, x1, x17
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x11, x13, x1
        and     x13, x4, x9
        adcs    x5, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        stp     x11, x5, [sp, #144]
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [sp, #160]
        adc     x17, x14, xzr
        stp     x2, x17, [sp, #176]
        mov     x0, sp
        ldr     q1, [sp, #48]
        ldp     x9, x2, [sp, #48]
        ldr     q0, [sp, #48]
        ldp     x4, x6, [sp, #64]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [sp, #80]
        xtn     v30.2s, v0.2d
        ldr     q1, [sp, #80]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [sp, #80]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x15, x3, x17
        sbcs    x3, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [x0]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        stp     x15, x3, [x0, #16]
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [x0, #32]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        ldp     x9, x17, [x0, #16]
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [x0]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [x0, #32]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x9
        adcs    x1, x1, x17
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x11, x13, x1
        and     x13, x4, x9
        adcs    x5, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        stp     x11, x5, [x0]
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [x0, #16]
        adc     x17, x14, xzr
        stp     x2, x17, [x0, #32]
        ldr     q3, [sp, #144]
        ldr     q25, [sp, #192]
        ldp     x13, x23, [sp, #192]
        ldp     x3, x21, [sp, #144]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #224]
        ldp     x8, x24, [sp, #160]
        subs    x6, x3, x21
        ldr     q0, [sp, #176]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #208]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #224]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #176]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #192]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #208]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #224]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #192]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #208]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #224]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #192]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #208]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #224]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #192]
        ldp     x21, x12, [sp, #208]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #224]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #192]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #208]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #224]
        ldr     q3, [sp, #144]
        ldr     q25, [sp, #96]
        ldp     x13, x23, [sp, #96]
        ldp     x3, x21, [sp, #144]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #128]
        ldp     x8, x24, [sp, #160]
        subs    x6, x3, x21
        ldr     q0, [sp, #176]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #112]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #128]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #176]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #96]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #112]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #128]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #96]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #112]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #128]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #96]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #112]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #128]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #96]
        ldp     x21, x12, [sp, #112]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #128]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x2, x24, x11
        stp     x22, x5, [sp, #96]
        adcs    x11, x13, x23
        adcs    x12, x8, x23
        stp     x2, x11, [sp, #112]
        adc     x13, x15, x23
        stp     x12, x13, [sp, #128]
        mov     x0, sp
        mov     x1, sp
        ldp     x5, x6, [x1]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x1, #16]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x1, #32]
        ldp     x4, x3, [sp, #224]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [x0]
        stp     x7, x8, [x0, #16]
        stp     x9, x10, [x0, #32]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x2, x4
        sbcs    x8, x11, x3
        ldp     x4, x3, [sp, #224]
        sbcs    x9, x12, x4
        sbcs    x10, x13, x3
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #144]
        stp     x7, x8, [sp, #160]
        stp     x9, x10, [sp, #176]
        ldr     q3, [sp, #240]
        ldr     q25, [x25, #96]
        ldp     x13, x23, [x25, #96]
        ldp     x3, x21, [sp, #240]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [x25, #128]
        ldp     x8, x24, [sp, #256]
        subs    x6, x3, x21
        ldr     q0, [sp, #272]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [x25, #112]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [x25, #128]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #272]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #240]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #256]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #272]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #240]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #256]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #272]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #240]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #256]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #272]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #240]
        ldp     x21, x12, [sp, #256]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #272]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #240]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #256]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #272]
        mov     x0, sp
        mov     x1, sp
        ldp     x5, x6, [x1]
        ldp     x4, x3, [sp, #96]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x1, #16]
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x1, #32]
        ldp     x4, x3, [sp, #128]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x2, x5, x4
        eor     x4, x4, x3
        adcs    x11, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x4, x7, x4
        adcs    x12, x8, x3
        adcs    x13, x9, x3
        adc     x3, x10, x3
        stp     x2, x11, [x0]
        stp     x4, x12, [x0, #16]
        stp     x13, x3, [x0, #32]
        ldp     x5, x6, [sp, #192]
        subs    x5, x5, x2
        sbcs    x6, x6, x11
        ldp     x7, x8, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x12
        ldp     x9, x10, [sp, #224]
        sbcs    x9, x9, x13
        sbcs    x10, x10, x3
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldr     q3, [sp, #144]
        ldr     q25, [sp, #288]
        ldp     x13, x23, [sp, #288]
        ldp     x3, x21, [sp, #144]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #320]
        ldp     x8, x24, [sp, #160]
        subs    x6, x3, x21
        ldr     q0, [sp, #176]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #304]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #320]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #176]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #144]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #160]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #176]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #144]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #160]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #176]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #144]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #160]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #176]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #144]
        ldp     x21, x12, [sp, #160]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #176]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #144]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #160]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #176]
        ldr     q3, [sp, #240]
        ldr     q25, [x26, #96]
        ldp     x13, x23, [x26, #96]
        ldp     x3, x21, [sp, #240]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [x26, #128]
        ldp     x8, x24, [sp, #256]
        subs    x6, x3, x21
        ldr     q0, [sp, #272]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [x26, #112]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [x26, #128]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #272]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #240]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #256]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #272]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #240]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #256]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #272]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #240]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #256]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #272]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #240]
        ldp     x21, x12, [sp, #256]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #272]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #240]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #256]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #272]
        ldp     x2, x27, [sp, #0x150]
        ldr     q3, [sp, #48]
        ldr     q25, [sp, #192]
        ldp     x13, x23, [sp, #192]
        ldp     x3, x21, [sp, #48]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #224]
        ldp     x8, x24, [sp, #64]
        subs    x6, x3, x21
        ldr     q0, [sp, #80]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #208]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #224]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #80]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #192]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #208]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #224]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #192]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #208]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #224]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #192]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #208]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #224]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #192]
        ldp     x21, x12, [sp, #208]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #224]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x2, x6, x20
        eor     x3, x20, x23
        adcs    x6, x7, x3
        adcs    x7, x24, x11
        adcs    x9, x13, x23
        adcs    x10, x8, x23
        adc     x11, x15, x23
        ldp     x4, x3, [sp, #144]
        subs    x5, x2, x4
        sbcs    x6, x6, x3
        ldp     x4, x3, [sp, #160]
        sbcs    x7, x7, x4
        sbcs    x8, x9, x3
        ldp     x4, x3, [sp, #176]
        sbcs    x9, x10, x4
        sbcs    x10, x11, x3
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x19, x5, x4
        eor     x4, x4, x3
        adcs    x24, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x0, x1, [x25, #96]
        ldp     x2, x3, [x25, #112]
        ldp     x4, x5, [x25, #128]
        orr     x20, x0, x1
        orr     x21, x2, x3
        orr     x22, x4, x5
        orr     x20, x20, x21
        orr     x20, x20, x22
        cmp     x20, xzr
        cset    x20, ne
        ldp     x6, x7, [x26, #96]
        ldp     x8, x9, [x26, #112]
        ldp     x10, x11, [x26, #128]
        orr     x21, x6, x7
        orr     x22, x8, x9
        orr     x23, x10, x11
        orr     x21, x21, x22
        orr     x21, x21, x23
        cmp     x21, xzr
        cset    x21, ne
        cmp     x21, x20
        ldp     x12, x13, [sp, #240]
        csel    x12, x0, x12, cc
        csel    x13, x1, x13, cc
        csel    x12, x6, x12, hi
        csel    x13, x7, x13, hi
        ldp     x14, x15, [sp, #256]
        csel    x14, x2, x14, cc
        csel    x15, x3, x15, cc
        csel    x14, x8, x14, hi
        csel    x15, x9, x15, hi
        ldp     x16, x17, [sp, #272]
        csel    x16, x4, x16, cc
        csel    x17, x5, x17, cc
        csel    x16, x10, x16, hi
        csel    x17, x11, x17, hi
        ldp     x20, x21, [x25]
        ldp     x0, x1, [sp]
        csel    x0, x20, x0, cc
        csel    x1, x21, x1, cc
        ldp     x20, x21, [x26]
        csel    x0, x20, x0, hi
        csel    x1, x21, x1, hi
        ldp     x20, x21, [x25, #16]
        ldp     x2, x3, [sp, #16]
        csel    x2, x20, x2, cc
        csel    x3, x21, x3, cc
        ldp     x20, x21, [x26, #16]
        csel    x2, x20, x2, hi
        csel    x3, x21, x3, hi
        ldp     x20, x21, [x25, #32]
        ldp     x4, x5, [sp, #32]
        csel    x4, x20, x4, cc
        csel    x5, x21, x5, cc
        ldp     x20, x21, [x26, #32]
        csel    x4, x20, x4, hi
        csel    x5, x21, x5, hi
        ldp     x20, x21, [x25, #48]
        csel    x6, x20, x19, cc
        csel    x7, x21, x24, cc
        ldp     x20, x21, [x26, #48]
        csel    x6, x20, x6, hi
        csel    x7, x21, x7, hi
        ldp     x20, x21, [x25, #64]
        ldp     x8, x9, [sp, #208]
        csel    x8, x20, x8, cc
        csel    x9, x21, x9, cc
        ldp     x20, x21, [x26, #64]
        csel    x8, x20, x8, hi
        csel    x9, x21, x9, hi
        ldp     x20, x21, [x25, #80]
        ldp     x10, x11, [sp, #224]
        csel    x10, x20, x10, cc
        csel    x11, x21, x11, cc
        ldp     x20, x21, [x26, #80]
        csel    x10, x20, x10, hi
        csel    x11, x21, x11, hi
        stp     x0, x1, [x27]
        stp     x2, x3, [x27, #16]
        stp     x4, x5, [x27, #32]
        stp     x6, x7, [x27, #48]
        stp     x8, x9, [x27, #64]
        stp     x10, x11, [x27, #80]
        stp     x12, x13, [x27, #96]
        stp     x14, x15, [x27, #112]
        stp     x16, x17, [x27, #128]
        CFI_INC_SP(384)
        CFI_POP1Z(x27)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

// Copy of p384_montjdouble

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)

Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble:
        CFI_START
        CFI_DEC_SP(416)
        CFI_STACKSAVE2X(x19,x20,336,344)
        CFI_STACKSAVE2X(x21,x22,352,360)
        CFI_STACKSAVE2X(x23,x24,368,376)
        CFI_STACKSAVE2X(x25,x26,384,392)
        CFI_STACKSAVE1Z(x27,400)
        mov     x25, x0
        mov     x26, x1
        mov     x0, sp
        ldr     q1, [x26, #96]
        ldp     x9, x2, [x26, #96]
        ldr     q0, [x26, #96]
        ldp     x4, x6, [x26, #112]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [x26, #128]
        xtn     v30.2s, v0.2d
        ldr     q1, [x26, #128]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [x26, #128]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x15, x3, x17
        sbcs    x3, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [x0]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        stp     x15, x3, [x0, #16]
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [x0, #32]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        ldp     x9, x17, [x0, #16]
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [x0]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [x0, #32]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x9
        adcs    x1, x1, x17
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x11, x13, x1
        and     x13, x4, x9
        adcs    x5, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        stp     x11, x5, [x0]
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [x0, #16]
        adc     x17, x14, xzr
        stp     x2, x17, [x0, #32]
        ldr     q1, [x26, #48]
        ldp     x9, x2, [x26, #48]
        ldr     q0, [x26, #48]
        ldp     x4, x6, [x26, #64]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [x26, #80]
        xtn     v30.2s, v0.2d
        ldr     q1, [x26, #80]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [x26, #80]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x15, x3, x17
        sbcs    x3, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [sp, #48]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        stp     x15, x3, [sp, #64]
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [sp, #80]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        ldp     x9, x17, [sp, #64]
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [sp, #48]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [sp, #80]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x9
        adcs    x1, x1, x17
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x11, x13, x1
        and     x13, x4, x9
        adcs    x5, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        stp     x11, x5, [sp, #48]
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [sp, #64]
        adc     x17, x14, xzr
        stp     x2, x17, [sp, #80]
        ldp     x5, x6, [x26]
        ldp     x4, x3, [sp]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x26, #16]
        ldp     x4, x3, [sp, #16]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x26, #32]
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
        stp     x5, x6, [sp, #240]
        stp     x7, x8, [sp, #256]
        stp     x9, x10, [sp, #272]
        mov     x2, sp
        ldp     x5, x6, [x26]
        ldp     x4, x3, [x2]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x26, #16]
        ldp     x4, x3, [x2, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x26, #32]
        ldp     x4, x3, [x2, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x13, x5, x4
        eor     x4, x4, x3
        adcs    x23, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x13, x23, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldr     q3, [sp, #240]
        ldr     q25, [sp, #192]
        ldp     x3, x21, [sp, #240]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #224]
        ldp     x8, x24, [sp, #256]
        subs    x6, x3, x21
        ldr     q0, [sp, #272]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #208]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #224]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #272]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [sp, #96]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #112]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #128]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [sp, #96]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #112]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #128]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [sp, #96]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [sp, #112]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #128]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #96]
        ldp     x21, x12, [sp, #112]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #128]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #96]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #112]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #128]
        ldp     x5, x6, [x26, #48]
        ldp     x4, x3, [x26, #96]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x26, #64]
        ldp     x4, x3, [x26, #112]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x26, #80]
        ldp     x4, x3, [x26, #128]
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
        stp     x5, x6, [sp, #240]
        stp     x7, x8, [sp, #256]
        stp     x9, x10, [sp, #272]
        ldr     q1, [sp, #96]
        ldp     x9, x2, [sp, #96]
        ldr     q0, [sp, #96]
        ldp     x4, x6, [sp, #112]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [sp, #128]
        xtn     v30.2s, v0.2d
        ldr     q1, [sp, #128]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [sp, #128]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x15, x3, x17
        sbcs    x3, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [sp, #288]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        stp     x15, x3, [sp, #304]
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [sp, #320]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        ldp     x9, x17, [sp, #304]
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [sp, #288]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [sp, #320]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x9
        adcs    x1, x1, x17
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x11, x13, x1
        and     x13, x4, x9
        adcs    x5, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        stp     x11, x5, [sp, #288]
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [sp, #304]
        adc     x17, x14, xzr
        stp     x2, x17, [sp, #320]
        ldr     q3, [x26]
        ldr     q25, [sp, #48]
        ldp     x13, x23, [sp, #48]
        ldp     x3, x21, [x26]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #80]
        ldp     x8, x24, [x26, #16]
        subs    x6, x3, x21
        ldr     q0, [x26, #32]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #64]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #80]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [x26, #32]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x26, x4, x16
        mov     x4, v27.d[0]
        sbcs    x27, x20, x11
        sbcs    x20, x9, x12
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #160]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #176]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #160]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #176]
        adds    x20, x22, x26
        mul     x10, x13, x14
        adcs    x11, x11, x27
        eor     x9, x8, x21
        adcs    x26, x19, x17
        stp     x20, x11, [sp, #144]
        adcs    x27, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #176]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #144]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #176]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x26
        eor     x1, x22, x9
        adcs    x24, x23, x27
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x26
        adcs    x15, x17, x27
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #144]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [sp, #160]
        adc     x12, x15, x23
        stp     x21, x12, [sp, #176]
        ldr     q1, [sp, #240]
        ldp     x9, x2, [sp, #240]
        ldr     q0, [sp, #240]
        ldp     x4, x6, [sp, #256]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [sp, #272]
        xtn     v30.2s, v0.2d
        ldr     q1, [sp, #272]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [sp, #272]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x19, x3, x17
        sbcs    x20, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [sp, #192]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [sp, #224]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [sp, #192]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [sp, #224]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x19
        adcs    x1, x1, x20
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x19, x13, x1
        and     x13, x4, x9
        adcs    x20, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [sp, #208]
        adc     x17, x14, xzr
        stp     x2, x17, [sp, #224]
        ldp     x0, x1, [sp, #288]
        mov     x6, #0xffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #304]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #320]
        sbcs    x10, x13, x0
        sbc     x11, x13, x1
        mov     x12, #0x9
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
        mov     x6, #0x1
        adc     x6, x12, x6
        ldp     x8, x9, [sp, #144]
        ldp     x10, x11, [sp, #160]
        ldp     x12, x13, [sp, #176]
        mov     x14, #0xc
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
        stp     x0, x1, [sp, #288]
        stp     x2, x3, [sp, #304]
        stp     x4, x5, [sp, #320]
        mov     x2, sp
        ldp     x4, x3, [x2]
        subs    x5, x19, x4
        sbcs    x6, x20, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [x2, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [x2, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #240]
        stp     x7, x8, [sp, #256]
        stp     x9, x10, [sp, #272]
        ldr     q1, [sp, #48]
        ldp     x9, x2, [sp, #48]
        ldr     q0, [sp, #48]
        ldp     x4, x6, [sp, #64]
        rev64   v21.4s, v1.4s
        uzp2    v28.4s, v1.4s, v1.4s
        umulh   x7, x9, x2
        xtn     v17.2s, v1.2d
        mul     v27.4s, v21.4s, v0.4s
        ldr     q20, [sp, #80]
        xtn     v30.2s, v0.2d
        ldr     q1, [sp, #80]
        uzp2    v31.4s, v0.4s, v0.4s
        ldp     x5, x10, [sp, #80]
        umulh   x8, x9, x4
        uaddlp  v3.2d, v27.4s
        umull   v16.2d, v30.2s, v17.2s
        mul     x16, x9, x4
        umull   v27.2d, v30.2s, v28.2s
        shrn    v0.2s, v20.2d, #32
        xtn     v7.2s, v20.2d
        shl     v20.2d, v3.2d, #32
        umull   v3.2d, v31.2s, v28.2s
        mul     x3, x2, x4
        umlal   v20.2d, v30.2s, v17.2s
        umull   v22.2d, v7.2s, v0.2s
        usra    v27.2d, v16.2d, #32
        umulh   x11, x2, x4
        movi    v21.2d, #0xffffffff
        uzp2    v28.4s, v1.4s, v1.4s
        adds    x15, x16, x7
        and     v5.16b, v27.16b, v21.16b
        adcs    x3, x3, x8
        usra    v3.2d, v27.2d, #32
        dup     v29.2d, x6
        adcs    x16, x11, xzr
        mov     x14, v20.d[0]
        umlal   v5.2d, v31.2s, v17.2s
        mul     x8, x9, x2
        mov     x7, v20.d[1]
        shl     v19.2d, v22.2d, #33
        xtn     v25.2s, v29.2d
        rev64   v31.4s, v1.4s
        lsl     x13, x14, #32
        uzp2    v6.4s, v29.4s, v29.4s
        umlal   v19.2d, v7.2s, v7.2s
        usra    v3.2d, v5.2d, #32
        adds    x1, x8, x8
        umulh   x8, x4, x4
        add     x12, x13, x14
        mul     v17.4s, v31.4s, v29.4s
        xtn     v4.2s, v1.2d
        adcs    x14, x15, x15
        lsr     x13, x12, #32
        adcs    x15, x3, x3
        umull   v31.2d, v25.2s, v28.2s
        adcs    x11, x16, x16
        umull   v21.2d, v25.2s, v4.2s
        mov     x17, v3.d[0]
        umull   v18.2d, v6.2s, v28.2s
        adc     x16, x8, xzr
        uaddlp  v16.2d, v17.4s
        movi    v1.2d, #0xffffffff
        subs    x13, x13, x12
        usra    v31.2d, v21.2d, #32
        sbc     x8, x12, xzr
        adds    x17, x17, x1
        mul     x1, x4, x4
        shl     v28.2d, v16.2d, #32
        mov     x3, v3.d[1]
        adcs    x14, x7, x14
        extr    x7, x8, x13, #32
        adcs    x13, x3, x15
        and     v3.16b, v31.16b, v1.16b
        adcs    x11, x1, x11
        lsr     x1, x8, #32
        umlal   v3.2d, v6.2s, v4.2s
        usra    v18.2d, v31.2d, #32
        adc     x3, x16, xzr
        adds    x1, x1, x12
        umlal   v28.2d, v25.2s, v4.2s
        adc     x16, xzr, xzr
        subs    x15, x17, x7
        sbcs    x7, x14, x1
        lsl     x1, x15, #32
        sbcs    x16, x13, x16
        add     x8, x1, x15
        usra    v18.2d, v3.2d, #32
        sbcs    x14, x11, xzr
        lsr     x1, x8, #32
        sbcs    x17, x3, xzr
        sbc     x11, x12, xzr
        subs    x13, x1, x8
        umulh   x12, x4, x10
        sbc     x1, x8, xzr
        extr    x13, x1, x13, #32
        lsr     x1, x1, #32
        adds    x15, x1, x8
        adc     x1, xzr, xzr
        subs    x7, x7, x13
        sbcs    x13, x16, x15
        lsl     x3, x7, #32
        umulh   x16, x2, x5
        sbcs    x15, x14, x1
        add     x7, x3, x7
        sbcs    x3, x17, xzr
        lsr     x1, x7, #32
        sbcs    x14, x11, xzr
        sbc     x11, x8, xzr
        subs    x8, x1, x7
        sbc     x1, x7, xzr
        extr    x8, x1, x8, #32
        lsr     x1, x1, #32
        adds    x1, x1, x7
        adc     x17, xzr, xzr
        subs    x13, x13, x8
        umulh   x8, x9, x6
        sbcs    x1, x15, x1
        sbcs    x19, x3, x17
        sbcs    x20, x14, xzr
        mul     x17, x2, x5
        sbcs    x11, x11, xzr
        stp     x13, x1, [sp, #192]
        sbc     x14, x7, xzr
        mul     x7, x4, x10
        subs    x1, x9, x2
        csetm   x15, cc
        cneg    x1, x1, cc
        stp     x11, x14, [sp, #224]
        mul     x14, x9, x6
        adds    x17, x8, x17
        adcs    x7, x16, x7
        adc     x13, x12, xzr
        subs    x12, x5, x6
        cneg    x3, x12, cc
        cinv    x16, x15, cc
        mul     x8, x1, x3
        umulh   x1, x1, x3
        eor     x12, x8, x16
        adds    x11, x17, x14
        adcs    x3, x7, x17
        adcs    x15, x13, x7
        adc     x8, x13, xzr
        adds    x3, x3, x14
        adcs    x15, x15, x17
        adcs    x17, x8, x7
        eor     x1, x1, x16
        adc     x13, x13, xzr
        subs    x9, x9, x4
        csetm   x8, cc
        cneg    x9, x9, cc
        subs    x4, x2, x4
        cneg    x4, x4, cc
        csetm   x7, cc
        subs    x2, x10, x6
        cinv    x8, x8, cc
        cneg    x2, x2, cc
        cmn     x16, #0x1
        adcs    x11, x11, x12
        mul     x12, x9, x2
        adcs    x3, x3, x1
        adcs    x15, x15, x16
        umulh   x9, x9, x2
        adcs    x17, x17, x16
        adc     x13, x13, x16
        subs    x1, x10, x5
        cinv    x2, x7, cc
        cneg    x1, x1, cc
        eor     x9, x9, x8
        cmn     x8, #0x1
        eor     x7, x12, x8
        mul     x12, x4, x1
        adcs    x3, x3, x7
        adcs    x7, x15, x9
        adcs    x15, x17, x8
        umulh   x4, x4, x1
        adc     x8, x13, x8
        cmn     x2, #0x1
        eor     x1, x12, x2
        adcs    x1, x7, x1
        ldp     x7, x16, [sp, #192]
        eor     x12, x4, x2
        adcs    x4, x15, x12
        ldp     x15, x12, [sp, #224]
        adc     x8, x8, x2
        adds    x13, x14, x14
        umulh   x14, x5, x10
        adcs    x2, x11, x11
        adcs    x3, x3, x3
        adcs    x1, x1, x1
        adcs    x4, x4, x4
        adcs    x11, x8, x8
        adc     x8, xzr, xzr
        adds    x13, x13, x7
        adcs    x2, x2, x16
        mul     x16, x5, x10
        adcs    x3, x3, x19
        adcs    x1, x1, x20
        umulh   x5, x5, x5
        lsl     x9, x13, #32
        add     x9, x9, x13
        adcs    x4, x4, x15
        mov     x13, v28.d[1]
        adcs    x15, x11, x12
        lsr     x7, x9, #32
        adc     x11, x8, xzr
        subs    x7, x7, x9
        umulh   x10, x10, x10
        sbc     x17, x9, xzr
        extr    x7, x17, x7, #32
        lsr     x17, x17, #32
        adds    x17, x17, x9
        adc     x12, xzr, xzr
        subs    x8, x2, x7
        sbcs    x17, x3, x17
        lsl     x7, x8, #32
        sbcs    x2, x1, x12
        add     x3, x7, x8
        sbcs    x12, x4, xzr
        lsr     x1, x3, #32
        sbcs    x7, x15, xzr
        sbc     x15, x9, xzr
        subs    x1, x1, x3
        sbc     x4, x3, xzr
        lsr     x9, x4, #32
        extr    x8, x4, x1, #32
        adds    x9, x9, x3
        adc     x4, xzr, xzr
        subs    x1, x17, x8
        lsl     x17, x1, #32
        sbcs    x8, x2, x9
        sbcs    x9, x12, x4
        add     x17, x17, x1
        mov     x1, v18.d[1]
        lsr     x2, x17, #32
        sbcs    x7, x7, xzr
        mov     x12, v18.d[0]
        sbcs    x15, x15, xzr
        sbc     x3, x3, xzr
        subs    x4, x2, x17
        sbc     x2, x17, xzr
        adds    x12, x13, x12
        adcs    x16, x16, x1
        lsr     x13, x2, #32
        extr    x1, x2, x4, #32
        adc     x2, x14, xzr
        adds    x4, x13, x17
        mul     x13, x6, x6
        adc     x14, xzr, xzr
        subs    x1, x8, x1
        sbcs    x4, x9, x4
        mov     x9, v28.d[0]
        sbcs    x7, x7, x14
        sbcs    x8, x15, xzr
        sbcs    x3, x3, xzr
        sbc     x14, x17, xzr
        adds    x17, x9, x9
        adcs    x12, x12, x12
        mov     x15, v19.d[0]
        adcs    x9, x16, x16
        umulh   x6, x6, x6
        adcs    x16, x2, x2
        adc     x2, xzr, xzr
        adds    x11, x11, x8
        adcs    x3, x3, xzr
        adcs    x14, x14, xzr
        adcs    x8, xzr, xzr
        adds    x13, x1, x13
        mov     x1, v19.d[1]
        adcs    x6, x4, x6
        mov     x4, #0xffffffff
        adcs    x15, x7, x15
        adcs    x7, x11, x5
        adcs    x1, x3, x1
        adcs    x14, x14, x10
        adc     x11, x8, xzr
        adds    x6, x6, x17
        adcs    x8, x15, x12
        adcs    x3, x7, x9
        adcs    x15, x1, x16
        mov     x16, #0xffffffff00000001
        adcs    x14, x14, x2
        mov     x2, #0x1
        adc     x17, x11, xzr
        cmn     x13, x16
        adcs    xzr, x6, x4
        adcs    xzr, x8, x2
        adcs    xzr, x3, xzr
        adcs    xzr, x15, xzr
        adcs    xzr, x14, xzr
        adc     x1, x17, xzr
        neg     x9, x1
        and     x1, x16, x9
        adds    x11, x13, x1
        and     x13, x4, x9
        adcs    x5, x6, x13
        and     x1, x2, x9
        adcs    x7, x8, x1
        stp     x11, x5, [sp, #192]
        adcs    x11, x3, xzr
        adcs    x2, x15, xzr
        stp     x7, x11, [sp, #208]
        adc     x17, x14, xzr
        stp     x2, x17, [sp, #224]
        ldp     x5, x6, [sp, #240]
        ldp     x4, x3, [sp, #48]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #256]
        ldp     x4, x3, [sp, #64]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #272]
        ldp     x4, x3, [sp, #80]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, cc
        mov     x4, #0xffffffff
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [x25, #96]
        stp     x7, x8, [x25, #112]
        stp     x9, x10, [x25, #128]
        ldr     q3, [sp, #288]
        ldr     q25, [sp, #96]
        ldp     x13, x23, [sp, #96]
        ldp     x3, x21, [sp, #288]
        rev64   v23.4s, v25.4s
        uzp1    v17.4s, v25.4s, v3.4s
        umulh   x15, x3, x13
        mul     v6.4s, v23.4s, v3.4s
        uzp1    v3.4s, v3.4s, v3.4s
        ldr     q27, [sp, #128]
        ldp     x8, x24, [sp, #304]
        subs    x6, x3, x21
        ldr     q0, [sp, #320]
        movi    v23.2d, #0xffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4s, v27.4s
        uzp2    v25.4s, v27.4s, v27.4s
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2s, v0.2d
        xtn     v24.2s, v27.2d
        cneg    x20, x7, cc
        ldp     x6, x14, [sp, #112]
        mul     v27.4s, v4.4s, v0.4s
        uaddlp  v20.2d, v6.4s
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4s, v0.4s, v0.4s
        umull   v21.2d, v22.2s, v25.2s
        shl     v0.2d, v20.2d, #32
        umlal   v0.2d, v3.2s, v17.2s
        mul     x22, x8, x6
        umull   v1.2d, v6.2s, v25.2s
        subs    x12, x3, x8
        umull   v20.2d, v22.2s, v24.2s
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2d, v20.2d, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2d, v21.2d, #32
        adds    x22, x15, x7
        and     v26.16b, v21.16b, v23.16b
        adcs    x16, x12, x15
        uaddlp  v25.2d, v27.4s
        adcs    x9, x19, x12
        umlal   v26.2d, v6.2s, v24.2s
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2d, v25.2d, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2d, v22.2s, v24.2s
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2d, v26.2d, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [sp, #128]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [sp, #320]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x26, x4, x16
        mov     x4, v27.d[0]
        sbcs    x27, x20, x11
        sbcs    x20, x9, x12
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [sp, #256]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [sp, #272]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [sp, #256]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [sp, #272]
        adds    x20, x22, x26
        mul     x10, x13, x14
        adcs    x11, x11, x27
        eor     x9, x8, x21
        adcs    x26, x19, x17
        stp     x20, x11, [sp, #240]
        adcs    x27, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [sp, #272]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [sp, #240]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [sp, #272]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x26
        eor     x1, x22, x9
        adcs    x24, x23, x27
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x26
        adcs    x15, x17, x27
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [sp, #240]
        adcs    x5, x13, x23
        adcs    x12, x8, x23
        stp     x14, x5, [sp, #256]
        adc     x19, x15, x23
        ldp     x1, x2, [sp, #144]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        lsl     x0, x1, #2
        ldp     x7, x8, [sp, #288]
        subs    x0, x0, x7
        extr    x1, x2, x1, #62
        sbcs    x1, x1, x8
        ldp     x7, x8, [sp, #304]
        extr    x2, x3, x2, #62
        sbcs    x2, x2, x7
        extr    x3, x4, x3, #62
        sbcs    x3, x3, x8
        extr    x4, x5, x4, #62
        ldp     x7, x8, [sp, #320]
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
        stp     x0, x1, [x25]
        stp     x2, x3, [x25, #16]
        stp     x4, x5, [x25, #32]
        ldp     x0, x1, [sp, #192]
        mov     x6, #0xffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #208]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #224]
        sbcs    x10, x13, x0
        sbc     x11, x13, x1
        lsl     x0, x6, #3
        extr    x1, x7, x6, #61
        extr    x2, x8, x7, #61
        extr    x3, x9, x8, #61
        extr    x4, x10, x9, #61
        extr    x5, x11, x10, #61
        lsr     x6, x11, #61
        add     x6, x6, #0x1
        ldp     x8, x9, [sp, #240]
        ldp     x10, x11, [sp, #256]
        mov     x14, #0x3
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
        mul     x15, x14, x19
        umulh   x13, x14, x19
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
        stp     x0, x1, [x25, #48]
        stp     x2, x3, [x25, #64]
        stp     x4, x5, [x25, #80]
        CFI_STACKLOAD2(x19,x20,336)
        CFI_STACKLOAD2(x21,x22,352)
        CFI_STACKLOAD2(x23,x24,368)
        CFI_STACKLOAD2(x25,x26,384)
        CFI_STACKLOAD1Z(x27,400)
        CFI_INC_SP(416)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)

// Copy of p384_montjmixadd

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjmixadd)

Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjmixadd:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_DEC_SP(288)
        mov     x24, x0
        mov     x25, x1
        mov     x26, x2
        ldp     x2, x3, [x25, #96]
        ldp     x4, x5, [x25, #112]
        ldp     x6, x7, [x25, #128]
        mul     x14, x2, x3
        mul     x15, x2, x4
        mul     x16, x3, x4
        mul     x8, x2, x2
        mul     x10, x3, x3
        mul     x12, x4, x4
        umulh   x17, x2, x3
        adds    x15, x15, x17
        umulh   x17, x2, x4
        adcs    x16, x16, x17
        umulh   x17, x3, x4
        adcs    x17, x17, xzr
        umulh   x9, x2, x2
        umulh   x11, x3, x3
        umulh   x13, x4, x4
        adds    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x16, x16, x16
        adcs    x17, x17, x17
        adc     x13, x13, xzr
        adds    x9, x9, x14
        adcs    x10, x10, x15
        adcs    x11, x11, x16
        adcs    x12, x12, x17
        adc     x13, x13, xzr
        lsl     x16, x8, #32
        add     x8, x16, x8
        lsr     x16, x8, #32
        subs    x16, x16, x8
        sbc     x15, x8, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x8
        adc     x14, xzr, xzr
        subs    x9, x9, x16
        sbcs    x10, x10, x15
        sbcs    x11, x11, x14
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbc     x8, x8, xzr
        lsl     x16, x9, #32
        add     x9, x16, x9
        lsr     x16, x9, #32
        subs    x16, x16, x9
        sbc     x15, x9, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x9
        adc     x14, xzr, xzr
        subs    x10, x10, x16
        sbcs    x11, x11, x15
        sbcs    x12, x12, x14
        sbcs    x13, x13, xzr
        sbcs    x8, x8, xzr
        sbc     x9, x9, xzr
        lsl     x16, x10, #32
        add     x10, x16, x10
        lsr     x16, x10, #32
        subs    x16, x16, x10
        sbc     x15, x10, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x10
        adc     x14, xzr, xzr
        subs    x11, x11, x16
        sbcs    x12, x12, x15
        sbcs    x13, x13, x14
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        stp     x11, x12, [sp]
        stp     x13, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        mul     x8, x2, x5
        mul     x14, x3, x6
        mul     x15, x4, x7
        umulh   x16, x2, x5
        umulh   x17, x3, x6
        umulh   x1, x4, x7
        adds    x16, x16, x14
        adcs    x17, x17, x15
        adc     x1, x1, xzr
        adds    x9, x16, x8
        adcs    x10, x17, x16
        adcs    x11, x1, x17
        adc     x12, x1, xzr
        adds    x10, x10, x8
        adcs    x11, x11, x16
        adcs    x12, x12, x17
        adc     x13, x1, xzr
        subs    x17, x2, x3
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x6, x5
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x9, x9, x16
        adcs    x10, x10, x15
        adcs    x11, x11, x14
        adcs    x12, x12, x14
        adc     x13, x13, x14
        subs    x17, x2, x4
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x7, x5
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x10, x10, x16
        adcs    x11, x11, x15
        adcs    x12, x12, x14
        adc     x13, x13, x14
        subs    x17, x3, x4
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x7, x6
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x11, x11, x16
        adcs    x12, x12, x15
        adc     x13, x13, x14
        adds    x8, x8, x8
        adcs    x9, x9, x9
        adcs    x10, x10, x10
        adcs    x11, x11, x11
        adcs    x12, x12, x12
        adcs    x13, x13, x13
        adc     x17, xzr, xzr
        ldp     x2, x3, [sp]
        adds    x8, x8, x2
        adcs    x9, x9, x3
        ldp     x2, x3, [sp, #16]
        adcs    x10, x10, x2
        adcs    x11, x11, x3
        ldp     x2, x3, [sp, #32]
        adcs    x12, x12, x2
        adcs    x13, x13, x3
        adc     x17, x17, xzr
        lsl     x4, x8, #32
        add     x8, x4, x8
        lsr     x4, x8, #32
        subs    x4, x4, x8
        sbc     x3, x8, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x8
        adc     x2, xzr, xzr
        subs    x9, x9, x4
        sbcs    x10, x10, x3
        sbcs    x11, x11, x2
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbc     x8, x8, xzr
        lsl     x4, x9, #32
        add     x9, x4, x9
        lsr     x4, x9, #32
        subs    x4, x4, x9
        sbc     x3, x9, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x9
        adc     x2, xzr, xzr
        subs    x10, x10, x4
        sbcs    x11, x11, x3
        sbcs    x12, x12, x2
        sbcs    x13, x13, xzr
        sbcs    x8, x8, xzr
        sbc     x9, x9, xzr
        lsl     x4, x10, #32
        add     x10, x4, x10
        lsr     x4, x10, #32
        subs    x4, x4, x10
        sbc     x3, x10, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x10
        adc     x2, xzr, xzr
        subs    x11, x11, x4
        sbcs    x12, x12, x3
        sbcs    x13, x13, x2
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        adds    x17, x17, x8
        adcs    x8, x9, xzr
        adcs    x9, x10, xzr
        adcs    x10, xzr, xzr
        mul     x1, x5, x5
        adds    x11, x11, x1
        mul     x14, x6, x6
        mul     x15, x7, x7
        umulh   x1, x5, x5
        adcs    x12, x12, x1
        umulh   x1, x6, x6
        adcs    x13, x13, x14
        adcs    x17, x17, x1
        umulh   x1, x7, x7
        adcs    x8, x8, x15
        adcs    x9, x9, x1
        adc     x10, x10, xzr
        mul     x1, x5, x6
        mul     x14, x5, x7
        mul     x15, x6, x7
        umulh   x16, x5, x6
        adds    x14, x14, x16
        umulh   x16, x5, x7
        adcs    x15, x15, x16
        umulh   x16, x6, x7
        adc     x16, x16, xzr
        adds    x1, x1, x1
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x16, x16, x16
        adc     x5, xzr, xzr
        adds    x12, x12, x1
        adcs    x13, x13, x14
        adcs    x17, x17, x15
        adcs    x8, x8, x16
        adcs    x9, x9, x5
        adc     x10, x10, xzr
        mov     x1, #-4294967295
        mov     x14, #4294967295
        mov     x15, #1
        cmn     x11, x1
        adcs    xzr, x12, x14
        adcs    xzr, x13, x15
        adcs    xzr, x17, xzr
        adcs    xzr, x8, xzr
        adcs    xzr, x9, xzr
        adc     x10, x10, xzr
        neg     x10, x10
        and     x1, x1, x10
        adds    x11, x11, x1
        and     x14, x14, x10
        adcs    x12, x12, x14
        and     x15, x15, x10
        adcs    x13, x13, x15
        adcs    x17, x17, xzr
        adcs    x8, x8, xzr
        adc     x9, x9, xzr
        stp     x11, x12, [sp]
        stp     x13, x17, [sp, #16]
        stp     x8, x9, [sp, #32]
        ldp     x3, x4, [x25, #96]
        ldp     x5, x6, [x25, #112]
        ldp     x7, x8, [x25, #128]
        ldp     x9, x10, [x26, #48]
        ldp     x11, x12, [x26, #64]
        ldp     x13, x14, [x26, #80]
        mul     x15, x3, x9
        mul     x21, x4, x10
        mul     x22, x5, x11
        umulh   x23, x3, x9
        umulh   x0, x4, x10
        umulh   x1, x5, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x3, x4
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x3, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x4, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        stp     x19, x20, [sp, #48]
        stp     x1, x15, [sp, #64]
        stp     x16, x17, [sp, #80]
        mul     x15, x6, x12
        mul     x21, x7, x13
        mul     x22, x8, x14
        umulh   x23, x6, x12
        umulh   x0, x7, x13
        umulh   x1, x8, x14
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x13, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x13
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        ngc     x3, xzr
        cmn     x3, #1
        eor     x6, x6, x3
        adcs    x6, x6, xzr
        eor     x7, x7, x3
        adcs    x7, x7, xzr
        eor     x8, x8, x3
        adc     x8, x8, xzr
        subs    x9, x9, x12
        sbcs    x10, x10, x13
        sbcs    x11, x11, x14
        ngc     x14, xzr
        cmn     x14, #1
        eor     x9, x9, x14
        adcs    x9, x9, xzr
        eor     x10, x10, x14
        adcs    x10, x10, xzr
        eor     x11, x11, x14
        adc     x11, x11, xzr
        eor     x14, x3, x14
        ldp     x21, x22, [sp, #48]
        adds    x15, x15, x21
        adcs    x16, x16, x22
        ldp     x21, x22, [sp, #64]
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        ldp     x21, x22, [sp, #80]
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adc     x2, xzr, xzr
        stp     x15, x16, [sp, #48]
        stp     x17, x19, [sp, #64]
        stp     x20, x1, [sp, #80]
        mul     x15, x6, x9
        mul     x21, x7, x10
        mul     x22, x8, x11
        umulh   x23, x6, x9
        umulh   x0, x7, x10
        umulh   x1, x8, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x7, x8, [sp, #80]
        cmn     x14, #1
        eor     x15, x15, x14
        adcs    x15, x15, x3
        eor     x16, x16, x14
        adcs    x16, x16, x4
        eor     x17, x17, x14
        adcs    x17, x17, x5
        eor     x19, x19, x14
        adcs    x19, x19, x6
        eor     x20, x20, x14
        adcs    x20, x20, x7
        eor     x1, x1, x14
        adcs    x1, x1, x8
        adcs    x9, x14, x2
        adcs    x10, x14, xzr
        adcs    x11, x14, xzr
        adc     x12, x14, xzr
        adds    x19, x19, x3
        adcs    x20, x20, x4
        adcs    x1, x1, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x7
        adcs    x11, x11, x8
        adc     x12, x12, x2
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x11, x11, x17
        adc     x12, x12, xzr
        add     x22, x12, #1
        lsl     x21, x22, #32
        subs    x0, x22, x21
        sbc     x21, x21, xzr
        adds    x19, x19, x0
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csetm   x22, lo
        mov     x23, #4294967295
        and     x23, x23, x22
        adds    x19, x19, x23
        eor     x23, x23, x22
        adcs    x20, x20, x23
        mov     x23, #-2
        and     x23, x23, x22
        adcs    x1, x1, x23
        adcs    x9, x9, x22
        adcs    x10, x10, x22
        adc     x11, x11, x22
        stp     x19, x20, [sp, #48]
        stp     x1, x9, [sp, #64]
        stp     x10, x11, [sp, #80]
        ldp     x3, x4, [sp]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [sp, #32]
        ldp     x9, x10, [x26]
        ldp     x11, x12, [x26, #16]
        ldp     x13, x14, [x26, #32]
        mul     x15, x3, x9
        mul     x21, x4, x10
        mul     x22, x5, x11
        umulh   x23, x3, x9
        umulh   x0, x4, x10
        umulh   x1, x5, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x3, x4
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x3, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x4, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        stp     x19, x20, [sp, #96]
        stp     x1, x15, [sp, #112]
        stp     x16, x17, [sp, #128]
        mul     x15, x6, x12
        mul     x21, x7, x13
        mul     x22, x8, x14
        umulh   x23, x6, x12
        umulh   x0, x7, x13
        umulh   x1, x8, x14
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x13, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x13
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        ngc     x3, xzr
        cmn     x3, #1
        eor     x6, x6, x3
        adcs    x6, x6, xzr
        eor     x7, x7, x3
        adcs    x7, x7, xzr
        eor     x8, x8, x3
        adc     x8, x8, xzr
        subs    x9, x9, x12
        sbcs    x10, x10, x13
        sbcs    x11, x11, x14
        ngc     x14, xzr
        cmn     x14, #1
        eor     x9, x9, x14
        adcs    x9, x9, xzr
        eor     x10, x10, x14
        adcs    x10, x10, xzr
        eor     x11, x11, x14
        adc     x11, x11, xzr
        eor     x14, x3, x14
        ldp     x21, x22, [sp, #96]
        adds    x15, x15, x21
        adcs    x16, x16, x22
        ldp     x21, x22, [sp, #112]
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        ldp     x21, x22, [sp, #128]
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adc     x2, xzr, xzr
        stp     x15, x16, [sp, #96]
        stp     x17, x19, [sp, #112]
        stp     x20, x1, [sp, #128]
        mul     x15, x6, x9
        mul     x21, x7, x10
        mul     x22, x8, x11
        umulh   x23, x6, x9
        umulh   x0, x7, x10
        umulh   x1, x8, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [sp, #128]
        cmn     x14, #1
        eor     x15, x15, x14
        adcs    x15, x15, x3
        eor     x16, x16, x14
        adcs    x16, x16, x4
        eor     x17, x17, x14
        adcs    x17, x17, x5
        eor     x19, x19, x14
        adcs    x19, x19, x6
        eor     x20, x20, x14
        adcs    x20, x20, x7
        eor     x1, x1, x14
        adcs    x1, x1, x8
        adcs    x9, x14, x2
        adcs    x10, x14, xzr
        adcs    x11, x14, xzr
        adc     x12, x14, xzr
        adds    x19, x19, x3
        adcs    x20, x20, x4
        adcs    x1, x1, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x7
        adcs    x11, x11, x8
        adc     x12, x12, x2
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x11, x11, x17
        adc     x12, x12, xzr
        add     x22, x12, #1
        lsl     x21, x22, #32
        subs    x0, x22, x21
        sbc     x21, x21, xzr
        adds    x19, x19, x0
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csetm   x22, lo
        mov     x23, #4294967295
        and     x23, x23, x22
        adds    x19, x19, x23
        eor     x23, x23, x22
        adcs    x20, x20, x23
        mov     x23, #-2
        and     x23, x23, x22
        adcs    x1, x1, x23
        adcs    x9, x9, x22
        adcs    x10, x10, x22
        adc     x11, x11, x22
        stp     x19, x20, [sp, #96]
        stp     x1, x9, [sp, #112]
        stp     x10, x11, [sp, #128]
        ldp     x3, x4, [sp]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [sp, #32]
        ldp     x9, x10, [sp, #48]
        ldp     x11, x12, [sp, #64]
        ldp     x13, x14, [sp, #80]
        mul     x15, x3, x9
        mul     x21, x4, x10
        mul     x22, x5, x11
        umulh   x23, x3, x9
        umulh   x0, x4, x10
        umulh   x1, x5, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x3, x4
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x3, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x4, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        stp     x19, x20, [sp, #48]
        stp     x1, x15, [sp, #64]
        stp     x16, x17, [sp, #80]
        mul     x15, x6, x12
        mul     x21, x7, x13
        mul     x22, x8, x14
        umulh   x23, x6, x12
        umulh   x0, x7, x13
        umulh   x1, x8, x14
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x13, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x13
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        ngc     x3, xzr
        cmn     x3, #1
        eor     x6, x6, x3
        adcs    x6, x6, xzr
        eor     x7, x7, x3
        adcs    x7, x7, xzr
        eor     x8, x8, x3
        adc     x8, x8, xzr
        subs    x9, x9, x12
        sbcs    x10, x10, x13
        sbcs    x11, x11, x14
        ngc     x14, xzr
        cmn     x14, #1
        eor     x9, x9, x14
        adcs    x9, x9, xzr
        eor     x10, x10, x14
        adcs    x10, x10, xzr
        eor     x11, x11, x14
        adc     x11, x11, xzr
        eor     x14, x3, x14
        ldp     x21, x22, [sp, #48]
        adds    x15, x15, x21
        adcs    x16, x16, x22
        ldp     x21, x22, [sp, #64]
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        ldp     x21, x22, [sp, #80]
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adc     x2, xzr, xzr
        stp     x15, x16, [sp, #48]
        stp     x17, x19, [sp, #64]
        stp     x20, x1, [sp, #80]
        mul     x15, x6, x9
        mul     x21, x7, x10
        mul     x22, x8, x11
        umulh   x23, x6, x9
        umulh   x0, x7, x10
        umulh   x1, x8, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x7, x8, [sp, #80]
        cmn     x14, #1
        eor     x15, x15, x14
        adcs    x15, x15, x3
        eor     x16, x16, x14
        adcs    x16, x16, x4
        eor     x17, x17, x14
        adcs    x17, x17, x5
        eor     x19, x19, x14
        adcs    x19, x19, x6
        eor     x20, x20, x14
        adcs    x20, x20, x7
        eor     x1, x1, x14
        adcs    x1, x1, x8
        adcs    x9, x14, x2
        adcs    x10, x14, xzr
        adcs    x11, x14, xzr
        adc     x12, x14, xzr
        adds    x19, x19, x3
        adcs    x20, x20, x4
        adcs    x1, x1, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x7
        adcs    x11, x11, x8
        adc     x12, x12, x2
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x11, x11, x17
        adc     x12, x12, xzr
        add     x22, x12, #1
        lsl     x21, x22, #32
        subs    x0, x22, x21
        sbc     x21, x21, xzr
        adds    x19, x19, x0
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csetm   x22, lo
        mov     x23, #4294967295
        and     x23, x23, x22
        adds    x19, x19, x23
        eor     x23, x23, x22
        adcs    x20, x20, x23
        mov     x23, #-2
        and     x23, x23, x22
        adcs    x1, x1, x23
        adcs    x9, x9, x22
        adcs    x10, x10, x22
        adc     x11, x11, x22
        stp     x19, x20, [sp, #48]
        stp     x1, x9, [sp, #64]
        stp     x10, x11, [sp, #80]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [x25]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [x25, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [x25, #32]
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
        ldp     x4, x3, [x25, #48]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #64]
        ldp     x4, x3, [x25, #64]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #80]
        ldp     x4, x3, [x25, #80]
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
        ldp     x2, x3, [sp, #240]
        ldp     x4, x5, [sp, #256]
        ldp     x6, x7, [sp, #272]
        mul     x14, x2, x3
        mul     x15, x2, x4
        mul     x16, x3, x4
        mul     x8, x2, x2
        mul     x10, x3, x3
        mul     x12, x4, x4
        umulh   x17, x2, x3
        adds    x15, x15, x17
        umulh   x17, x2, x4
        adcs    x16, x16, x17
        umulh   x17, x3, x4
        adcs    x17, x17, xzr
        umulh   x9, x2, x2
        umulh   x11, x3, x3
        umulh   x13, x4, x4
        adds    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x16, x16, x16
        adcs    x17, x17, x17
        adc     x13, x13, xzr
        adds    x9, x9, x14
        adcs    x10, x10, x15
        adcs    x11, x11, x16
        adcs    x12, x12, x17
        adc     x13, x13, xzr
        lsl     x16, x8, #32
        add     x8, x16, x8
        lsr     x16, x8, #32
        subs    x16, x16, x8
        sbc     x15, x8, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x8
        adc     x14, xzr, xzr
        subs    x9, x9, x16
        sbcs    x10, x10, x15
        sbcs    x11, x11, x14
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbc     x8, x8, xzr
        lsl     x16, x9, #32
        add     x9, x16, x9
        lsr     x16, x9, #32
        subs    x16, x16, x9
        sbc     x15, x9, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x9
        adc     x14, xzr, xzr
        subs    x10, x10, x16
        sbcs    x11, x11, x15
        sbcs    x12, x12, x14
        sbcs    x13, x13, xzr
        sbcs    x8, x8, xzr
        sbc     x9, x9, xzr
        lsl     x16, x10, #32
        add     x10, x16, x10
        lsr     x16, x10, #32
        subs    x16, x16, x10
        sbc     x15, x10, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x10
        adc     x14, xzr, xzr
        subs    x11, x11, x16
        sbcs    x12, x12, x15
        sbcs    x13, x13, x14
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        stp     x11, x12, [sp, #144]
        stp     x13, x8, [sp, #160]
        stp     x9, x10, [sp, #176]
        mul     x8, x2, x5
        mul     x14, x3, x6
        mul     x15, x4, x7
        umulh   x16, x2, x5
        umulh   x17, x3, x6
        umulh   x1, x4, x7
        adds    x16, x16, x14
        adcs    x17, x17, x15
        adc     x1, x1, xzr
        adds    x9, x16, x8
        adcs    x10, x17, x16
        adcs    x11, x1, x17
        adc     x12, x1, xzr
        adds    x10, x10, x8
        adcs    x11, x11, x16
        adcs    x12, x12, x17
        adc     x13, x1, xzr
        subs    x17, x2, x3
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x6, x5
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x9, x9, x16
        adcs    x10, x10, x15
        adcs    x11, x11, x14
        adcs    x12, x12, x14
        adc     x13, x13, x14
        subs    x17, x2, x4
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x7, x5
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x10, x10, x16
        adcs    x11, x11, x15
        adcs    x12, x12, x14
        adc     x13, x13, x14
        subs    x17, x3, x4
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x7, x6
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x11, x11, x16
        adcs    x12, x12, x15
        adc     x13, x13, x14
        adds    x8, x8, x8
        adcs    x9, x9, x9
        adcs    x10, x10, x10
        adcs    x11, x11, x11
        adcs    x12, x12, x12
        adcs    x13, x13, x13
        adc     x17, xzr, xzr
        ldp     x2, x3, [sp, #144]
        adds    x8, x8, x2
        adcs    x9, x9, x3
        ldp     x2, x3, [sp, #160]
        adcs    x10, x10, x2
        adcs    x11, x11, x3
        ldp     x2, x3, [sp, #176]
        adcs    x12, x12, x2
        adcs    x13, x13, x3
        adc     x17, x17, xzr
        lsl     x4, x8, #32
        add     x8, x4, x8
        lsr     x4, x8, #32
        subs    x4, x4, x8
        sbc     x3, x8, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x8
        adc     x2, xzr, xzr
        subs    x9, x9, x4
        sbcs    x10, x10, x3
        sbcs    x11, x11, x2
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbc     x8, x8, xzr
        lsl     x4, x9, #32
        add     x9, x4, x9
        lsr     x4, x9, #32
        subs    x4, x4, x9
        sbc     x3, x9, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x9
        adc     x2, xzr, xzr
        subs    x10, x10, x4
        sbcs    x11, x11, x3
        sbcs    x12, x12, x2
        sbcs    x13, x13, xzr
        sbcs    x8, x8, xzr
        sbc     x9, x9, xzr
        lsl     x4, x10, #32
        add     x10, x4, x10
        lsr     x4, x10, #32
        subs    x4, x4, x10
        sbc     x3, x10, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x10
        adc     x2, xzr, xzr
        subs    x11, x11, x4
        sbcs    x12, x12, x3
        sbcs    x13, x13, x2
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        adds    x17, x17, x8
        adcs    x8, x9, xzr
        adcs    x9, x10, xzr
        adcs    x10, xzr, xzr
        mul     x1, x5, x5
        adds    x11, x11, x1
        mul     x14, x6, x6
        mul     x15, x7, x7
        umulh   x1, x5, x5
        adcs    x12, x12, x1
        umulh   x1, x6, x6
        adcs    x13, x13, x14
        adcs    x17, x17, x1
        umulh   x1, x7, x7
        adcs    x8, x8, x15
        adcs    x9, x9, x1
        adc     x10, x10, xzr
        mul     x1, x5, x6
        mul     x14, x5, x7
        mul     x15, x6, x7
        umulh   x16, x5, x6
        adds    x14, x14, x16
        umulh   x16, x5, x7
        adcs    x15, x15, x16
        umulh   x16, x6, x7
        adc     x16, x16, xzr
        adds    x1, x1, x1
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x16, x16, x16
        adc     x5, xzr, xzr
        adds    x12, x12, x1
        adcs    x13, x13, x14
        adcs    x17, x17, x15
        adcs    x8, x8, x16
        adcs    x9, x9, x5
        adc     x10, x10, xzr
        mov     x1, #-4294967295
        mov     x14, #4294967295
        mov     x15, #1
        cmn     x11, x1
        adcs    xzr, x12, x14
        adcs    xzr, x13, x15
        adcs    xzr, x17, xzr
        adcs    xzr, x8, xzr
        adcs    xzr, x9, xzr
        adc     x10, x10, xzr
        neg     x10, x10
        and     x1, x1, x10
        adds    x11, x11, x1
        and     x14, x14, x10
        adcs    x12, x12, x14
        and     x15, x15, x10
        adcs    x13, x13, x15
        adcs    x17, x17, xzr
        adcs    x8, x8, xzr
        adc     x9, x9, xzr
        stp     x11, x12, [sp, #144]
        stp     x13, x17, [sp, #160]
        stp     x8, x9, [sp, #176]
        ldp     x2, x3, [sp, #48]
        ldp     x4, x5, [sp, #64]
        ldp     x6, x7, [sp, #80]
        mul     x14, x2, x3
        mul     x15, x2, x4
        mul     x16, x3, x4
        mul     x8, x2, x2
        mul     x10, x3, x3
        mul     x12, x4, x4
        umulh   x17, x2, x3
        adds    x15, x15, x17
        umulh   x17, x2, x4
        adcs    x16, x16, x17
        umulh   x17, x3, x4
        adcs    x17, x17, xzr
        umulh   x9, x2, x2
        umulh   x11, x3, x3
        umulh   x13, x4, x4
        adds    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x16, x16, x16
        adcs    x17, x17, x17
        adc     x13, x13, xzr
        adds    x9, x9, x14
        adcs    x10, x10, x15
        adcs    x11, x11, x16
        adcs    x12, x12, x17
        adc     x13, x13, xzr
        lsl     x16, x8, #32
        add     x8, x16, x8
        lsr     x16, x8, #32
        subs    x16, x16, x8
        sbc     x15, x8, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x8
        adc     x14, xzr, xzr
        subs    x9, x9, x16
        sbcs    x10, x10, x15
        sbcs    x11, x11, x14
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbc     x8, x8, xzr
        lsl     x16, x9, #32
        add     x9, x16, x9
        lsr     x16, x9, #32
        subs    x16, x16, x9
        sbc     x15, x9, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x9
        adc     x14, xzr, xzr
        subs    x10, x10, x16
        sbcs    x11, x11, x15
        sbcs    x12, x12, x14
        sbcs    x13, x13, xzr
        sbcs    x8, x8, xzr
        sbc     x9, x9, xzr
        lsl     x16, x10, #32
        add     x10, x16, x10
        lsr     x16, x10, #32
        subs    x16, x16, x10
        sbc     x15, x10, xzr
        extr    x16, x15, x16, #32
        lsr     x15, x15, #32
        adds    x15, x15, x10
        adc     x14, xzr, xzr
        subs    x11, x11, x16
        sbcs    x12, x12, x15
        sbcs    x13, x13, x14
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        stp     x11, x12, [sp]
        stp     x13, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        mul     x8, x2, x5
        mul     x14, x3, x6
        mul     x15, x4, x7
        umulh   x16, x2, x5
        umulh   x17, x3, x6
        umulh   x1, x4, x7
        adds    x16, x16, x14
        adcs    x17, x17, x15
        adc     x1, x1, xzr
        adds    x9, x16, x8
        adcs    x10, x17, x16
        adcs    x11, x1, x17
        adc     x12, x1, xzr
        adds    x10, x10, x8
        adcs    x11, x11, x16
        adcs    x12, x12, x17
        adc     x13, x1, xzr
        subs    x17, x2, x3
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x6, x5
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x9, x9, x16
        adcs    x10, x10, x15
        adcs    x11, x11, x14
        adcs    x12, x12, x14
        adc     x13, x13, x14
        subs    x17, x2, x4
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x7, x5
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x10, x10, x16
        adcs    x11, x11, x15
        adcs    x12, x12, x14
        adc     x13, x13, x14
        subs    x17, x3, x4
        cneg    x17, x17, lo
        csetm   x14, lo
        subs    x15, x7, x6
        cneg    x15, x15, lo
        mul     x16, x17, x15
        umulh   x15, x17, x15
        cinv    x14, x14, lo
        eor     x16, x16, x14
        eor     x15, x15, x14
        cmn     x14, #1
        adcs    x11, x11, x16
        adcs    x12, x12, x15
        adc     x13, x13, x14
        adds    x8, x8, x8
        adcs    x9, x9, x9
        adcs    x10, x10, x10
        adcs    x11, x11, x11
        adcs    x12, x12, x12
        adcs    x13, x13, x13
        adc     x17, xzr, xzr
        ldp     x2, x3, [sp]
        adds    x8, x8, x2
        adcs    x9, x9, x3
        ldp     x2, x3, [sp, #16]
        adcs    x10, x10, x2
        adcs    x11, x11, x3
        ldp     x2, x3, [sp, #32]
        adcs    x12, x12, x2
        adcs    x13, x13, x3
        adc     x17, x17, xzr
        lsl     x4, x8, #32
        add     x8, x4, x8
        lsr     x4, x8, #32
        subs    x4, x4, x8
        sbc     x3, x8, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x8
        adc     x2, xzr, xzr
        subs    x9, x9, x4
        sbcs    x10, x10, x3
        sbcs    x11, x11, x2
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbc     x8, x8, xzr
        lsl     x4, x9, #32
        add     x9, x4, x9
        lsr     x4, x9, #32
        subs    x4, x4, x9
        sbc     x3, x9, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x9
        adc     x2, xzr, xzr
        subs    x10, x10, x4
        sbcs    x11, x11, x3
        sbcs    x12, x12, x2
        sbcs    x13, x13, xzr
        sbcs    x8, x8, xzr
        sbc     x9, x9, xzr
        lsl     x4, x10, #32
        add     x10, x4, x10
        lsr     x4, x10, #32
        subs    x4, x4, x10
        sbc     x3, x10, xzr
        extr    x4, x3, x4, #32
        lsr     x3, x3, #32
        adds    x3, x3, x10
        adc     x2, xzr, xzr
        subs    x11, x11, x4
        sbcs    x12, x12, x3
        sbcs    x13, x13, x2
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        adds    x17, x17, x8
        adcs    x8, x9, xzr
        adcs    x9, x10, xzr
        adcs    x10, xzr, xzr
        mul     x1, x5, x5
        adds    x11, x11, x1
        mul     x14, x6, x6
        mul     x15, x7, x7
        umulh   x1, x5, x5
        adcs    x12, x12, x1
        umulh   x1, x6, x6
        adcs    x13, x13, x14
        adcs    x17, x17, x1
        umulh   x1, x7, x7
        adcs    x8, x8, x15
        adcs    x9, x9, x1
        adc     x10, x10, xzr
        mul     x1, x5, x6
        mul     x14, x5, x7
        mul     x15, x6, x7
        umulh   x16, x5, x6
        adds    x14, x14, x16
        umulh   x16, x5, x7
        adcs    x15, x15, x16
        umulh   x16, x6, x7
        adc     x16, x16, xzr
        adds    x1, x1, x1
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x16, x16, x16
        adc     x5, xzr, xzr
        adds    x12, x12, x1
        adcs    x13, x13, x14
        adcs    x17, x17, x15
        adcs    x8, x8, x16
        adcs    x9, x9, x5
        adc     x10, x10, xzr
        mov     x1, #-4294967295
        mov     x14, #4294967295
        mov     x15, #1
        cmn     x11, x1
        adcs    xzr, x12, x14
        adcs    xzr, x13, x15
        adcs    xzr, x17, xzr
        adcs    xzr, x8, xzr
        adcs    xzr, x9, xzr
        adc     x10, x10, xzr
        neg     x10, x10
        and     x1, x1, x10
        adds    x11, x11, x1
        and     x14, x14, x10
        adcs    x12, x12, x14
        and     x15, x15, x10
        adcs    x13, x13, x15
        adcs    x17, x17, xzr
        adcs    x8, x8, xzr
        adc     x9, x9, xzr
        stp     x11, x12, [sp]
        stp     x13, x17, [sp, #16]
        stp     x8, x9, [sp, #32]
        ldp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #160]
        ldp     x7, x8, [sp, #176]
        ldp     x9, x10, [x25]
        ldp     x11, x12, [x25, #16]
        ldp     x13, x14, [x25, #32]
        mul     x15, x3, x9
        mul     x21, x4, x10
        mul     x22, x5, x11
        umulh   x23, x3, x9
        umulh   x0, x4, x10
        umulh   x1, x5, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x3, x4
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x3, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x4, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        stp     x19, x20, [sp, #192]
        stp     x1, x15, [sp, #208]
        stp     x16, x17, [sp, #224]
        mul     x15, x6, x12
        mul     x21, x7, x13
        mul     x22, x8, x14
        umulh   x23, x6, x12
        umulh   x0, x7, x13
        umulh   x1, x8, x14
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x13, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x13
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        ngc     x3, xzr
        cmn     x3, #1
        eor     x6, x6, x3
        adcs    x6, x6, xzr
        eor     x7, x7, x3
        adcs    x7, x7, xzr
        eor     x8, x8, x3
        adc     x8, x8, xzr
        subs    x9, x9, x12
        sbcs    x10, x10, x13
        sbcs    x11, x11, x14
        ngc     x14, xzr
        cmn     x14, #1
        eor     x9, x9, x14
        adcs    x9, x9, xzr
        eor     x10, x10, x14
        adcs    x10, x10, xzr
        eor     x11, x11, x14
        adc     x11, x11, xzr
        eor     x14, x3, x14
        ldp     x21, x22, [sp, #192]
        adds    x15, x15, x21
        adcs    x16, x16, x22
        ldp     x21, x22, [sp, #208]
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        ldp     x21, x22, [sp, #224]
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adc     x2, xzr, xzr
        stp     x15, x16, [sp, #192]
        stp     x17, x19, [sp, #208]
        stp     x20, x1, [sp, #224]
        mul     x15, x6, x9
        mul     x21, x7, x10
        mul     x22, x8, x11
        umulh   x23, x6, x9
        umulh   x0, x7, x10
        umulh   x1, x8, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        ldp     x3, x4, [sp, #192]
        ldp     x5, x6, [sp, #208]
        ldp     x7, x8, [sp, #224]
        cmn     x14, #1
        eor     x15, x15, x14
        adcs    x15, x15, x3
        eor     x16, x16, x14
        adcs    x16, x16, x4
        eor     x17, x17, x14
        adcs    x17, x17, x5
        eor     x19, x19, x14
        adcs    x19, x19, x6
        eor     x20, x20, x14
        adcs    x20, x20, x7
        eor     x1, x1, x14
        adcs    x1, x1, x8
        adcs    x9, x14, x2
        adcs    x10, x14, xzr
        adcs    x11, x14, xzr
        adc     x12, x14, xzr
        adds    x19, x19, x3
        adcs    x20, x20, x4
        adcs    x1, x1, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x7
        adcs    x11, x11, x8
        adc     x12, x12, x2
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x11, x11, x17
        adc     x12, x12, xzr
        add     x22, x12, #1
        lsl     x21, x22, #32
        subs    x0, x22, x21
        sbc     x21, x21, xzr
        adds    x19, x19, x0
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csetm   x22, lo
        mov     x23, #4294967295
        and     x23, x23, x22
        adds    x19, x19, x23
        eor     x23, x23, x22
        adcs    x20, x20, x23
        mov     x23, #-2
        and     x23, x23, x22
        adcs    x1, x1, x23
        adcs    x9, x9, x22
        adcs    x10, x10, x22
        adc     x11, x11, x22
        stp     x19, x20, [sp, #192]
        stp     x1, x9, [sp, #208]
        stp     x10, x11, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #160]
        ldp     x7, x8, [sp, #176]
        ldp     x9, x10, [sp, #96]
        ldp     x11, x12, [sp, #112]
        ldp     x13, x14, [sp, #128]
        mul     x15, x3, x9
        mul     x21, x4, x10
        mul     x22, x5, x11
        umulh   x23, x3, x9
        umulh   x0, x4, x10
        umulh   x1, x5, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x3, x4
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x3, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x4, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        stp     x19, x20, [sp, #96]
        stp     x1, x15, [sp, #112]
        stp     x16, x17, [sp, #128]
        mul     x15, x6, x12
        mul     x21, x7, x13
        mul     x22, x8, x14
        umulh   x23, x6, x12
        umulh   x0, x7, x13
        umulh   x1, x8, x14
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x13, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x13
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        ngc     x3, xzr
        cmn     x3, #1
        eor     x6, x6, x3
        adcs    x6, x6, xzr
        eor     x7, x7, x3
        adcs    x7, x7, xzr
        eor     x8, x8, x3
        adc     x8, x8, xzr
        subs    x9, x9, x12
        sbcs    x10, x10, x13
        sbcs    x11, x11, x14
        ngc     x14, xzr
        cmn     x14, #1
        eor     x9, x9, x14
        adcs    x9, x9, xzr
        eor     x10, x10, x14
        adcs    x10, x10, xzr
        eor     x11, x11, x14
        adc     x11, x11, xzr
        eor     x14, x3, x14
        ldp     x21, x22, [sp, #96]
        adds    x15, x15, x21
        adcs    x16, x16, x22
        ldp     x21, x22, [sp, #112]
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        ldp     x21, x22, [sp, #128]
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adc     x2, xzr, xzr
        stp     x15, x16, [sp, #96]
        stp     x17, x19, [sp, #112]
        stp     x20, x1, [sp, #128]
        mul     x15, x6, x9
        mul     x21, x7, x10
        mul     x22, x8, x11
        umulh   x23, x6, x9
        umulh   x0, x7, x10
        umulh   x1, x8, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [sp, #128]
        cmn     x14, #1
        eor     x15, x15, x14
        adcs    x15, x15, x3
        eor     x16, x16, x14
        adcs    x16, x16, x4
        eor     x17, x17, x14
        adcs    x17, x17, x5
        eor     x19, x19, x14
        adcs    x19, x19, x6
        eor     x20, x20, x14
        adcs    x20, x20, x7
        eor     x1, x1, x14
        adcs    x1, x1, x8
        adcs    x9, x14, x2
        adcs    x10, x14, xzr
        adcs    x11, x14, xzr
        adc     x12, x14, xzr
        adds    x19, x19, x3
        adcs    x20, x20, x4
        adcs    x1, x1, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x7
        adcs    x11, x11, x8
        adc     x12, x12, x2
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x11, x11, x17
        adc     x12, x12, xzr
        add     x22, x12, #1
        lsl     x21, x22, #32
        subs    x0, x22, x21
        sbc     x21, x21, xzr
        adds    x19, x19, x0
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csetm   x22, lo
        mov     x23, #4294967295
        and     x23, x23, x22
        adds    x19, x19, x23
        eor     x23, x23, x22
        adcs    x20, x20, x23
        mov     x23, #-2
        and     x23, x23, x22
        adcs    x1, x1, x23
        adcs    x9, x9, x22
        adcs    x10, x10, x22
        adc     x11, x11, x22
        stp     x19, x20, [sp, #96]
        stp     x1, x9, [sp, #112]
        stp     x10, x11, [sp, #128]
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
        ldp     x5, x6, [sp, #256]
        ldp     x7, x8, [sp, #272]
        ldp     x9, x10, [x25, #96]
        ldp     x11, x12, [x25, #112]
        ldp     x13, x14, [x25, #128]
        mul     x15, x3, x9
        mul     x21, x4, x10
        mul     x22, x5, x11
        umulh   x23, x3, x9
        umulh   x0, x4, x10
        umulh   x1, x5, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x3, x4
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x3, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x4, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        stp     x19, x20, [sp, #240]
        stp     x1, x15, [sp, #256]
        stp     x16, x17, [sp, #272]
        mul     x15, x6, x12
        mul     x21, x7, x13
        mul     x22, x8, x14
        umulh   x23, x6, x12
        umulh   x0, x7, x13
        umulh   x1, x8, x14
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x13, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x13
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        ngc     x3, xzr
        cmn     x3, #1
        eor     x6, x6, x3
        adcs    x6, x6, xzr
        eor     x7, x7, x3
        adcs    x7, x7, xzr
        eor     x8, x8, x3
        adc     x8, x8, xzr
        subs    x9, x9, x12
        sbcs    x10, x10, x13
        sbcs    x11, x11, x14
        ngc     x14, xzr
        cmn     x14, #1
        eor     x9, x9, x14
        adcs    x9, x9, xzr
        eor     x10, x10, x14
        adcs    x10, x10, xzr
        eor     x11, x11, x14
        adc     x11, x11, xzr
        eor     x14, x3, x14
        ldp     x21, x22, [sp, #240]
        adds    x15, x15, x21
        adcs    x16, x16, x22
        ldp     x21, x22, [sp, #256]
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        ldp     x21, x22, [sp, #272]
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adc     x2, xzr, xzr
        stp     x15, x16, [sp, #240]
        stp     x17, x19, [sp, #256]
        stp     x20, x1, [sp, #272]
        mul     x15, x6, x9
        mul     x21, x7, x10
        mul     x22, x8, x11
        umulh   x23, x6, x9
        umulh   x0, x7, x10
        umulh   x1, x8, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        ldp     x3, x4, [sp, #240]
        ldp     x5, x6, [sp, #256]
        ldp     x7, x8, [sp, #272]
        cmn     x14, #1
        eor     x15, x15, x14
        adcs    x15, x15, x3
        eor     x16, x16, x14
        adcs    x16, x16, x4
        eor     x17, x17, x14
        adcs    x17, x17, x5
        eor     x19, x19, x14
        adcs    x19, x19, x6
        eor     x20, x20, x14
        adcs    x20, x20, x7
        eor     x1, x1, x14
        adcs    x1, x1, x8
        adcs    x9, x14, x2
        adcs    x10, x14, xzr
        adcs    x11, x14, xzr
        adc     x12, x14, xzr
        adds    x19, x19, x3
        adcs    x20, x20, x4
        adcs    x1, x1, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x7
        adcs    x11, x11, x8
        adc     x12, x12, x2
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x11, x11, x17
        adc     x12, x12, xzr
        add     x22, x12, #1
        lsl     x21, x22, #32
        subs    x0, x22, x21
        sbc     x21, x21, xzr
        adds    x19, x19, x0
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csetm   x22, lo
        mov     x23, #4294967295
        and     x23, x23, x22
        adds    x19, x19, x23
        eor     x23, x23, x22
        adcs    x20, x20, x23
        mov     x23, #-2
        and     x23, x23, x22
        adcs    x1, x1, x23
        adcs    x9, x9, x22
        adcs    x10, x10, x22
        adc     x11, x11, x22
        stp     x19, x20, [sp, #240]
        stp     x1, x9, [sp, #256]
        stp     x10, x11, [sp, #272]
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
        ldp     x5, x6, [sp, #160]
        ldp     x7, x8, [sp, #176]
        ldp     x9, x10, [x25, #48]
        ldp     x11, x12, [x25, #64]
        ldp     x13, x14, [x25, #80]
        mul     x15, x3, x9
        mul     x21, x4, x10
        mul     x22, x5, x11
        umulh   x23, x3, x9
        umulh   x0, x4, x10
        umulh   x1, x5, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x3, x4
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x3, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x4, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        stp     x19, x20, [sp, #144]
        stp     x1, x15, [sp, #160]
        stp     x16, x17, [sp, #176]
        mul     x15, x6, x12
        mul     x21, x7, x13
        mul     x22, x8, x14
        umulh   x23, x6, x12
        umulh   x0, x7, x13
        umulh   x1, x8, x14
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x13, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x13
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        ngc     x3, xzr
        cmn     x3, #1
        eor     x6, x6, x3
        adcs    x6, x6, xzr
        eor     x7, x7, x3
        adcs    x7, x7, xzr
        eor     x8, x8, x3
        adc     x8, x8, xzr
        subs    x9, x9, x12
        sbcs    x10, x10, x13
        sbcs    x11, x11, x14
        ngc     x14, xzr
        cmn     x14, #1
        eor     x9, x9, x14
        adcs    x9, x9, xzr
        eor     x10, x10, x14
        adcs    x10, x10, xzr
        eor     x11, x11, x14
        adc     x11, x11, xzr
        eor     x14, x3, x14
        ldp     x21, x22, [sp, #144]
        adds    x15, x15, x21
        adcs    x16, x16, x22
        ldp     x21, x22, [sp, #160]
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        ldp     x21, x22, [sp, #176]
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adc     x2, xzr, xzr
        stp     x15, x16, [sp, #144]
        stp     x17, x19, [sp, #160]
        stp     x20, x1, [sp, #176]
        mul     x15, x6, x9
        mul     x21, x7, x10
        mul     x22, x8, x11
        umulh   x23, x6, x9
        umulh   x0, x7, x10
        umulh   x1, x8, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        ldp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #160]
        ldp     x7, x8, [sp, #176]
        cmn     x14, #1
        eor     x15, x15, x14
        adcs    x15, x15, x3
        eor     x16, x16, x14
        adcs    x16, x16, x4
        eor     x17, x17, x14
        adcs    x17, x17, x5
        eor     x19, x19, x14
        adcs    x19, x19, x6
        eor     x20, x20, x14
        adcs    x20, x20, x7
        eor     x1, x1, x14
        adcs    x1, x1, x8
        adcs    x9, x14, x2
        adcs    x10, x14, xzr
        adcs    x11, x14, xzr
        adc     x12, x14, xzr
        adds    x19, x19, x3
        adcs    x20, x20, x4
        adcs    x1, x1, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x7
        adcs    x11, x11, x8
        adc     x12, x12, x2
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x11, x11, x17
        adc     x12, x12, xzr
        add     x22, x12, #1
        lsl     x21, x22, #32
        subs    x0, x22, x21
        sbc     x21, x21, xzr
        adds    x19, x19, x0
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csetm   x22, lo
        mov     x23, #4294967295
        and     x23, x23, x22
        adds    x19, x19, x23
        eor     x23, x23, x22
        adcs    x20, x20, x23
        mov     x23, #-2
        and     x23, x23, x22
        adcs    x1, x1, x23
        adcs    x9, x9, x22
        adcs    x10, x10, x22
        adc     x11, x11, x22
        stp     x19, x20, [sp, #144]
        stp     x1, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x7, x8, [sp, #80]
        ldp     x9, x10, [sp, #192]
        ldp     x11, x12, [sp, #208]
        ldp     x13, x14, [sp, #224]
        mul     x15, x3, x9
        mul     x21, x4, x10
        mul     x22, x5, x11
        umulh   x23, x3, x9
        umulh   x0, x4, x10
        umulh   x1, x5, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x3, x4
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x3, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x4, x5
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        stp     x19, x20, [sp, #192]
        stp     x1, x15, [sp, #208]
        stp     x16, x17, [sp, #224]
        mul     x15, x6, x12
        mul     x21, x7, x13
        mul     x22, x8, x14
        umulh   x23, x6, x12
        umulh   x0, x7, x13
        umulh   x1, x8, x14
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x13, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x12
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x14, x13
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        ngc     x3, xzr
        cmn     x3, #1
        eor     x6, x6, x3
        adcs    x6, x6, xzr
        eor     x7, x7, x3
        adcs    x7, x7, xzr
        eor     x8, x8, x3
        adc     x8, x8, xzr
        subs    x9, x9, x12
        sbcs    x10, x10, x13
        sbcs    x11, x11, x14
        ngc     x14, xzr
        cmn     x14, #1
        eor     x9, x9, x14
        adcs    x9, x9, xzr
        eor     x10, x10, x14
        adcs    x10, x10, xzr
        eor     x11, x11, x14
        adc     x11, x11, xzr
        eor     x14, x3, x14
        ldp     x21, x22, [sp, #192]
        adds    x15, x15, x21
        adcs    x16, x16, x22
        ldp     x21, x22, [sp, #208]
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        ldp     x21, x22, [sp, #224]
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adc     x2, xzr, xzr
        stp     x15, x16, [sp, #192]
        stp     x17, x19, [sp, #208]
        stp     x20, x1, [sp, #224]
        mul     x15, x6, x9
        mul     x21, x7, x10
        mul     x22, x8, x11
        umulh   x23, x6, x9
        umulh   x0, x7, x10
        umulh   x1, x8, x11
        adds    x23, x23, x21
        adcs    x0, x0, x22
        adc     x1, x1, xzr
        adds    x16, x23, x15
        adcs    x17, x0, x23
        adcs    x19, x1, x0
        adc     x20, x1, xzr
        adds    x17, x17, x15
        adcs    x19, x19, x23
        adcs    x20, x20, x0
        adc     x1, x1, xzr
        subs    x0, x6, x7
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x16, x16, x21
        adcs    x17, x17, x22
        adcs    x19, x19, x23
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x6, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x9
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x17, x17, x21
        adcs    x19, x19, x22
        adcs    x20, x20, x23
        adc     x1, x1, x23
        subs    x0, x7, x8
        cneg    x0, x0, lo
        csetm   x23, lo
        subs    x22, x11, x10
        cneg    x22, x22, lo
        mul     x21, x0, x22
        umulh   x22, x0, x22
        cinv    x23, x23, lo
        eor     x21, x21, x23
        eor     x22, x22, x23
        cmn     x23, #1
        adcs    x19, x19, x21
        adcs    x20, x20, x22
        adc     x1, x1, x23
        ldp     x3, x4, [sp, #192]
        ldp     x5, x6, [sp, #208]
        ldp     x7, x8, [sp, #224]
        cmn     x14, #1
        eor     x15, x15, x14
        adcs    x15, x15, x3
        eor     x16, x16, x14
        adcs    x16, x16, x4
        eor     x17, x17, x14
        adcs    x17, x17, x5
        eor     x19, x19, x14
        adcs    x19, x19, x6
        eor     x20, x20, x14
        adcs    x20, x20, x7
        eor     x1, x1, x14
        adcs    x1, x1, x8
        adcs    x9, x14, x2
        adcs    x10, x14, xzr
        adcs    x11, x14, xzr
        adc     x12, x14, xzr
        adds    x19, x19, x3
        adcs    x20, x20, x4
        adcs    x1, x1, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x7
        adcs    x11, x11, x8
        adc     x12, x12, x2
        lsl     x23, x15, #32
        add     x15, x23, x15
        lsr     x23, x15, #32
        subs    x23, x23, x15
        sbc     x22, x15, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x15
        adc     x21, xzr, xzr
        subs    x16, x16, x23
        sbcs    x17, x17, x22
        sbcs    x19, x19, x21
        sbcs    x20, x20, xzr
        sbcs    x1, x1, xzr
        sbc     x15, x15, xzr
        lsl     x23, x16, #32
        add     x16, x23, x16
        lsr     x23, x16, #32
        subs    x23, x23, x16
        sbc     x22, x16, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x16
        adc     x21, xzr, xzr
        subs    x17, x17, x23
        sbcs    x19, x19, x22
        sbcs    x20, x20, x21
        sbcs    x1, x1, xzr
        sbcs    x15, x15, xzr
        sbc     x16, x16, xzr
        lsl     x23, x17, #32
        add     x17, x23, x17
        lsr     x23, x17, #32
        subs    x23, x23, x17
        sbc     x22, x17, xzr
        extr    x23, x22, x23, #32
        lsr     x22, x22, #32
        adds    x22, x22, x17
        adc     x21, xzr, xzr
        subs    x19, x19, x23
        sbcs    x20, x20, x22
        sbcs    x1, x1, x21
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbc     x17, x17, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x11, x11, x17
        adc     x12, x12, xzr
        add     x22, x12, #1
        lsl     x21, x22, #32
        subs    x0, x22, x21
        sbc     x21, x21, xzr
        adds    x19, x19, x0
        adcs    x20, x20, x21
        adcs    x1, x1, x22
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csetm   x22, lo
        mov     x23, #4294967295
        and     x23, x23, x22
        adds    x19, x19, x23
        eor     x23, x23, x22
        adcs    x20, x20, x23
        mov     x23, #-2
        and     x23, x23, x22
        adcs    x1, x1, x23
        adcs    x9, x9, x22
        adcs    x10, x10, x22
        adc     x11, x11, x22
        stp     x19, x20, [sp, #192]
        stp     x1, x9, [sp, #208]
        stp     x10, x11, [sp, #224]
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
        ldp     x0, x1, [x25, #96]
        ldp     x2, x3, [x25, #112]
        ldp     x4, x5, [x25, #128]
        orr     x6, x0, x1
        orr     x7, x2, x3
        orr     x8, x4, x5
        orr     x6, x6, x7
        orr     x6, x6, x8
        cmp     x6, xzr
        ldp     x0, x1, [sp]
        ldp     x19, x20, [x26]
        csel    x0, x0, x19, ne
        csel    x1, x1, x20, ne
        ldp     x2, x3, [sp, #16]
        ldp     x19, x20, [x26, #16]
        csel    x2, x2, x19, ne
        csel    x3, x3, x20, ne
        ldp     x4, x5, [sp, #32]
        ldp     x19, x20, [x26, #32]
        csel    x4, x4, x19, ne
        csel    x5, x5, x20, ne
        ldp     x6, x7, [sp, #192]
        ldp     x19, x20, [x26, #48]
        csel    x6, x6, x19, ne
        csel    x7, x7, x20, ne
        ldp     x8, x9, [sp, #208]
        ldp     x19, x20, [x26, #64]
        csel    x8, x8, x19, ne
        csel    x9, x9, x20, ne
        ldp     x10, x11, [sp, #224]
        ldp     x19, x20, [x26, #80]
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
        stp     x0, x1, [x24]
        stp     x2, x3, [x24, #16]
        stp     x4, x5, [x24, #32]
        stp     x6, x7, [x24, #48]
        stp     x8, x9, [x24, #64]
        stp     x10, x11, [x24, #80]
        stp     x12, x13, [x24, #96]
        stp     x14, x15, [x24, #112]
        stp     x16, x17, [x24, #128]
        CFI_INC_SP(288)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjmixadd)

// Copy of bignum_montinv_p384

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_p384:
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
        b       Lp384_montjscalarmuldouble_VARIABLE_TIME_inv_midloop
Lp384_montjscalarmuldouble_VARIABLE_TIME_inv_loop:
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
Lp384_montjscalarmuldouble_VARIABLE_TIME_inv_midloop:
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
        bne     Lp384_montjscalarmuldouble_VARIABLE_TIME_inv_loop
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_p384)

// Copy of bignum_montmul_p384

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        ldr     q3, [x1]
        ldr     q25, [x2]
        ldp     x13, x23, [x2]
        ldp     x3, x21, [x1]
        rev64   v23.4S, v25.4S
        uzp1    v17.4S, v25.4S, v3.4S
        umulh   x15, x3, x13
        mul     v6.4S, v23.4S, v3.4S
        uzp1    v3.4S, v3.4S, v3.4S
        ldr     q27, [x2, #32]
        ldp     x8, x24, [x1, #16]
        subs    x6, x3, x21
        ldr     q0, [x1, #32]
        movi    v23.2D, #0x00000000ffffffff
        csetm   x10, cc
        umulh   x19, x21, x23
        rev64   v4.4S, v27.4S
        uzp2    v25.4S, v27.4S, v27.4S
        cneg    x4, x6, cc
        subs    x7, x23, x13
        xtn     v22.2S, v0.2D
        xtn     v24.2S, v27.2D
        cneg    x20, x7, cc
        ldp     x6, x14, [x2, #16]
        mul     v27.4S, v4.4S, v0.4S
        uaddlp  v20.2D, v6.4S
        cinv    x5, x10, cc
        mul     x16, x4, x20
        uzp2    v6.4S, v0.4S, v0.4S
        umull   v21.2D, v22.2S, v25.2S
        shl     v0.2D, v20.2D, #32
        umlal   v0.2D, v3.2S, v17.2S
        mul     x22, x8, x6
        umull   v1.2D, v6.2S, v25.2S
        subs    x12, x3, x8
        umull   v20.2D, v22.2S, v24.2S
        cneg    x17, x12, cc
        umulh   x9, x8, x6
        mov     x12, v0.d[1]
        eor     x11, x16, x5
        mov     x7, v0.d[0]
        csetm   x10, cc
        usra    v21.2D, v20.2D, #32
        adds    x15, x15, x12
        adcs    x12, x19, x22
        umulh   x20, x4, x20
        adc     x19, x9, xzr
        usra    v1.2D, v21.2D, #32
        adds    x22, x15, x7
        and     v26.16B, v21.16B, v23.16B
        adcs    x16, x12, x15
        uaddlp  v25.2D, v27.4S
        adcs    x9, x19, x12
        umlal   v26.2D, v6.2S, v24.2S
        adc     x4, x19, xzr
        adds    x16, x16, x7
        shl     v27.2D, v25.2D, #32
        adcs    x9, x9, x15
        adcs    x4, x4, x12
        eor     x12, x20, x5
        adc     x15, x19, xzr
        subs    x20, x6, x13
        cneg    x20, x20, cc
        cinv    x10, x10, cc
        cmn     x5, #0x1
        mul     x19, x17, x20
        adcs    x11, x22, x11
        adcs    x12, x16, x12
        adcs    x9, x9, x5
        umulh   x17, x17, x20
        adcs    x22, x4, x5
        adc     x5, x15, x5
        subs    x16, x21, x8
        cneg    x20, x16, cc
        eor     x19, x19, x10
        csetm   x4, cc
        subs    x16, x6, x23
        cneg    x16, x16, cc
        umlal   v27.2D, v22.2S, v24.2S
        mul     x15, x20, x16
        cinv    x4, x4, cc
        cmn     x10, #0x1
        usra    v1.2D, v26.2D, #32
        adcs    x19, x12, x19
        eor     x17, x17, x10
        adcs    x9, x9, x17
        adcs    x22, x22, x10
        lsl     x12, x7, #32
        umulh   x20, x20, x16
        eor     x16, x15, x4
        ldp     x15, x17, [x2, #32]
        add     x2, x12, x7
        adc     x7, x5, x10
        ldp     x5, x10, [x1, #32]
        lsr     x1, x2, #32
        eor     x12, x20, x4
        subs    x1, x1, x2
        sbc     x20, x2, xzr
        cmn     x4, #0x1
        adcs    x9, x9, x16
        extr    x1, x20, x1, #32
        lsr     x20, x20, #32
        adcs    x22, x22, x12
        adc     x16, x7, x4
        adds    x12, x20, x2
        umulh   x7, x24, x14
        adc     x4, xzr, xzr
        subs    x1, x11, x1
        sbcs    x20, x19, x12
        sbcs    x12, x9, x4
        lsl     x9, x1, #32
        add     x1, x9, x1
        sbcs    x9, x22, xzr
        mul     x22, x24, x14
        sbcs    x16, x16, xzr
        lsr     x4, x1, #32
        sbc     x19, x2, xzr
        subs    x4, x4, x1
        sbc     x11, x1, xzr
        extr    x2, x11, x4, #32
        lsr     x4, x11, #32
        adds    x4, x4, x1
        adc     x11, xzr, xzr
        subs    x2, x20, x2
        sbcs    x4, x12, x4
        sbcs    x20, x9, x11
        lsl     x12, x2, #32
        add     x2, x12, x2
        sbcs    x9, x16, xzr
        lsr     x11, x2, #32
        sbcs    x19, x19, xzr
        sbc     x1, x1, xzr
        subs    x16, x11, x2
        sbc     x12, x2, xzr
        extr    x16, x12, x16, #32
        lsr     x12, x12, #32
        adds    x11, x12, x2
        adc     x12, xzr, xzr
        subs    x16, x4, x16
        mov     x4, v27.d[0]
        sbcs    x11, x20, x11
        sbcs    x20, x9, x12
        stp     x16, x11, [x0]
        sbcs    x11, x19, xzr
        sbcs    x9, x1, xzr
        stp     x20, x11, [x0, #16]
        mov     x1, v1.d[0]
        sbc     x20, x2, xzr
        subs    x12, x24, x5
        mov     x11, v27.d[1]
        cneg    x16, x12, cc
        csetm   x2, cc
        subs    x19, x15, x14
        mov     x12, v1.d[1]
        cinv    x2, x2, cc
        cneg    x19, x19, cc
        stp     x9, x20, [x0, #32]
        mul     x9, x16, x19
        adds    x4, x7, x4
        adcs    x11, x1, x11
        adc     x1, x12, xzr
        adds    x20, x4, x22
        umulh   x19, x16, x19
        adcs    x7, x11, x4
        eor     x16, x9, x2
        adcs    x9, x1, x11
        adc     x12, x1, xzr
        adds    x7, x7, x22
        adcs    x4, x9, x4
        adcs    x9, x12, x11
        adc     x12, x1, xzr
        cmn     x2, #0x1
        eor     x1, x19, x2
        adcs    x11, x20, x16
        adcs    x19, x7, x1
        adcs    x1, x4, x2
        adcs    x20, x9, x2
        adc     x2, x12, x2
        subs    x12, x24, x10
        cneg    x16, x12, cc
        csetm   x12, cc
        subs    x9, x17, x14
        cinv    x12, x12, cc
        cneg    x9, x9, cc
        subs    x3, x24, x3
        sbcs    x21, x5, x21
        mul     x24, x16, x9
        sbcs    x4, x10, x8
        ngc     x8, xzr
        subs    x10, x5, x10
        eor     x5, x24, x12
        csetm   x7, cc
        cneg    x24, x10, cc
        subs    x10, x17, x15
        cinv    x7, x7, cc
        cneg    x10, x10, cc
        subs    x14, x13, x14
        sbcs    x15, x23, x15
        eor     x13, x21, x8
        mul     x23, x24, x10
        sbcs    x17, x6, x17
        eor     x6, x3, x8
        ngc     x21, xzr
        umulh   x9, x16, x9
        cmn     x8, #0x1
        eor     x3, x23, x7
        adcs    x23, x6, xzr
        adcs    x13, x13, xzr
        eor     x16, x4, x8
        adc     x16, x16, xzr
        eor     x4, x17, x21
        umulh   x17, x24, x10
        cmn     x21, #0x1
        eor     x24, x14, x21
        eor     x6, x15, x21
        adcs    x15, x24, xzr
        adcs    x14, x6, xzr
        adc     x6, x4, xzr
        cmn     x12, #0x1
        eor     x4, x9, x12
        adcs    x19, x19, x5
        umulh   x5, x23, x15
        adcs    x1, x1, x4
        adcs    x10, x20, x12
        eor     x4, x17, x7
        ldp     x20, x9, [x0]
        adc     x2, x2, x12
        cmn     x7, #0x1
        adcs    x12, x1, x3
        ldp     x17, x24, [x0, #16]
        mul     x1, x16, x6
        adcs    x3, x10, x4
        adc     x2, x2, x7
        ldp     x7, x4, [x0, #32]
        adds    x20, x22, x20
        mul     x10, x13, x14
        adcs    x11, x11, x9
        eor     x9, x8, x21
        adcs    x21, x19, x17
        stp     x20, x11, [x0]
        adcs    x12, x12, x24
        mul     x8, x23, x15
        adcs    x3, x3, x7
        stp     x21, x12, [x0, #16]
        adcs    x12, x2, x4
        adc     x19, xzr, xzr
        subs    x21, x23, x16
        umulh   x2, x16, x6
        stp     x3, x12, [x0, #32]
        cneg    x3, x21, cc
        csetm   x24, cc
        umulh   x11, x13, x14
        subs    x21, x13, x16
        eor     x7, x8, x9
        cneg    x17, x21, cc
        csetm   x16, cc
        subs    x21, x6, x15
        cneg    x22, x21, cc
        cinv    x21, x24, cc
        subs    x20, x23, x13
        umulh   x12, x3, x22
        cneg    x23, x20, cc
        csetm   x24, cc
        subs    x20, x14, x15
        cinv    x24, x24, cc
        mul     x22, x3, x22
        cneg    x3, x20, cc
        subs    x13, x6, x14
        cneg    x20, x13, cc
        cinv    x15, x16, cc
        adds    x13, x5, x10
        mul     x4, x23, x3
        adcs    x11, x11, x1
        adc     x14, x2, xzr
        adds    x5, x13, x8
        adcs    x16, x11, x13
        umulh   x23, x23, x3
        adcs    x3, x14, x11
        adc     x1, x14, xzr
        adds    x10, x16, x8
        adcs    x6, x3, x13
        adcs    x8, x1, x11
        umulh   x13, x17, x20
        eor     x1, x4, x24
        adc     x4, x14, xzr
        cmn     x24, #0x1
        adcs    x1, x5, x1
        eor     x16, x23, x24
        eor     x11, x1, x9
        adcs    x23, x10, x16
        eor     x2, x22, x21
        adcs    x3, x6, x24
        mul     x14, x17, x20
        eor     x17, x13, x15
        adcs    x13, x8, x24
        adc     x8, x4, x24
        cmn     x21, #0x1
        adcs    x6, x23, x2
        mov     x16, #0xfffffffffffffffe
        eor     x20, x12, x21
        adcs    x20, x3, x20
        eor     x23, x14, x15
        adcs    x2, x13, x21
        adc     x8, x8, x21
        cmn     x15, #0x1
        ldp     x5, x4, [x0]
        ldp     x21, x12, [x0, #16]
        adcs    x22, x20, x23
        eor     x23, x22, x9
        adcs    x17, x2, x17
        adc     x22, x8, x15
        cmn     x9, #0x1
        adcs    x15, x7, x5
        ldp     x10, x14, [x0, #32]
        eor     x1, x6, x9
        lsl     x2, x15, #32
        adcs    x8, x11, x4
        adcs    x13, x1, x21
        eor     x1, x22, x9
        adcs    x24, x23, x12
        eor     x11, x17, x9
        adcs    x23, x11, x10
        adcs    x7, x1, x14
        adcs    x17, x9, x19
        adcs    x20, x9, xzr
        add     x1, x2, x15
        lsr     x3, x1, #32
        adcs    x11, x9, xzr
        adc     x9, x9, xzr
        subs    x3, x3, x1
        sbc     x6, x1, xzr
        adds    x24, x24, x5
        adcs    x4, x23, x4
        extr    x3, x6, x3, #32
        lsr     x6, x6, #32
        adcs    x21, x7, x21
        adcs    x15, x17, x12
        adcs    x7, x20, x10
        adcs    x20, x11, x14
        mov     x14, #0xffffffff
        adc     x22, x9, x19
        adds    x12, x6, x1
        adc     x10, xzr, xzr
        subs    x3, x8, x3
        sbcs    x12, x13, x12
        lsl     x9, x3, #32
        add     x3, x9, x3
        sbcs    x10, x24, x10
        sbcs    x24, x4, xzr
        lsr     x9, x3, #32
        sbcs    x21, x21, xzr
        sbc     x1, x1, xzr
        subs    x9, x9, x3
        sbc     x13, x3, xzr
        extr    x9, x13, x9, #32
        lsr     x13, x13, #32
        adds    x13, x13, x3
        adc     x6, xzr, xzr
        subs    x12, x12, x9
        sbcs    x17, x10, x13
        lsl     x2, x12, #32
        sbcs    x10, x24, x6
        add     x9, x2, x12
        sbcs    x6, x21, xzr
        lsr     x5, x9, #32
        sbcs    x21, x1, xzr
        sbc     x13, x3, xzr
        subs    x8, x5, x9
        sbc     x19, x9, xzr
        lsr     x12, x19, #32
        extr    x3, x19, x8, #32
        adds    x8, x12, x9
        adc     x1, xzr, xzr
        subs    x2, x17, x3
        sbcs    x12, x10, x8
        sbcs    x5, x6, x1
        sbcs    x3, x21, xzr
        sbcs    x19, x13, xzr
        sbc     x24, x9, xzr
        adds    x23, x15, x3
        adcs    x8, x7, x19
        adcs    x11, x20, x24
        adc     x9, x22, xzr
        add     x24, x9, #0x1
        lsl     x7, x24, #32
        subs    x21, x24, x7
        sbc     x10, x7, xzr
        adds    x6, x2, x21
        adcs    x7, x12, x10
        adcs    x24, x5, x24
        adcs    x13, x23, xzr
        adcs    x8, x8, xzr
        adcs    x15, x11, xzr
        csetm   x23, cc
        and     x11, x16, x23
        and     x20, x14, x23
        adds    x22, x6, x20
        eor     x3, x20, x23
        adcs    x5, x7, x3
        adcs    x14, x24, x11
        stp     x22, x5, [x0]
        adcs    x5, x13, x23
        adcs    x21, x8, x23
        stp     x14, x5, [x0, #16]
        adc     x12, x15, x23
        stp     x21, x12, [x0, #32]
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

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
.type S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table), 3072
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

.balign 16
S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table):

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
