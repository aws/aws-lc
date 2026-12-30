// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-384, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[6], point[18], bscalar[6]; output res[18]
//
// extern void p384_jscalarmuldouble_VARIABLE_TIME
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18],
//    const uint64_t bscalar[static 6]);
//
// Input and output points are assumed to be in Jacobian form, as for
// p384_jscalarmul: each point argument is a triple (x,y,z) representing
// the affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. The coordinates are in the usual
// (non-Montgomery) form; the Montgomery-domain analog is
// p384_montjscalarmuldouble_VARIABLE_TIME.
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

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)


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

S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME):
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument and point at the table of G multiples

        mov     res, x0

#if defined(__ELF__)
        adrp    gtab, S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table)
        add     gtab, gtab, :lo12:S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table)
#else
        adrp    gtab, S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table)@PAGE
        add     gtab, gtab, S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table)@PAGEOFF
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

// Set the first Jacobian table entry to the point, or to G with z = 1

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
        mov     x12, #1
        csel    x4, x4, x12, ne
        csel    x5, x5, xzr, ne
        csel    x6, x6, xzr, ne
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
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_recode)

        add     x0, digg
        add     x1, scalarg
        mov     x2, #7
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_384, none of these additions is exceptional.

        add     x0, tmp
        add     x1, jtab
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jdouble)

        add     x0, jtab+JACSIZE*1
        add     x1, jtab
        add     x2, tmp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

        add     x0, jtab+JACSIZE*2
        add     x1, jtab+JACSIZE*1
        add     x2, tmp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

        add     x0, jtab+JACSIZE*3
        add     x1, jtab+JACSIZE*2
        add     x2, tmp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

        add     x0, jtab+JACSIZE*4
        add     x1, jtab+JACSIZE*3
        add     x2, tmp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

        add     x0, jtab+JACSIZE*5
        add     x1, jtab+JACSIZE*4
        add     x2, tmp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

        add     x0, jtab+JACSIZE*6
        add     x1, jtab+JACSIZE*5
        add     x2, tmp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

        add     x0, jtab+JACSIZE*7
        add     x1, jtab+JACSIZE*6
        add     x2, tmp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (modular multiplications).

        add     x0, prodz
        add     x1, jtab+2*NUMSIZE
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*1
        add     x1, prodz
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*2
        add     x1, prodz+NUMSIZE*1
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*3
        add     x1, prodz+NUMSIZE*2
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*4
        add     x1, prodz+NUMSIZE*3
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*5
        add     x1, prodz+NUMSIZE*4
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*6
        add     x1, prodz+NUMSIZE*5
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Invert the full product

        add     x0, invp
        add     x1, prodz+NUMSIZE*6
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p384)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert the table entry, x / z_k^2 and y / z_k^3.
// Finally convert the entry 0 the same way using invp = 1 / z_0.

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*5
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Convert entry 7

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*7
        add     x1, jtab+JACSIZE*7
        add     x2, invz2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*7+NUMSIZE
        add     x1, jtab+JACSIZE*7+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*4
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Convert entry 6

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*6
        add     x1, jtab+JACSIZE*6
        add     x2, invz2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*6+NUMSIZE
        add     x1, jtab+JACSIZE*6+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Convert entry 5

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*5
        add     x1, jtab+JACSIZE*5
        add     x2, invz2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*5+NUMSIZE
        add     x1, jtab+JACSIZE*5+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Convert entry 4

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*4
        add     x1, jtab+JACSIZE*4
        add     x2, invz2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*4+NUMSIZE
        add     x1, jtab+JACSIZE*4+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*1
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Convert entry 3

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*3
        add     x1, jtab+JACSIZE*3
        add     x2, invz2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*3+NUMSIZE
        add     x1, jtab+JACSIZE*3+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Convert entry 2

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*2
        add     x1, jtab+JACSIZE*2
        add     x2, invz2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*2+NUMSIZE
        add     x1, jtab+JACSIZE*2+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, jtab+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Convert entry 1

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*1
        add     x1, jtab+JACSIZE*1
        add     x2, invz2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+AFFSIZE*1+NUMSIZE
        add     x1, jtab+JACSIZE*1+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

// Convert entry 0

        add     x0, invz2
        add     x1, invp
        add     x2, invp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invp
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab
        add     x1, jtab
        add     x2, invz2
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

        add     x0, atab+NUMSIZE
        add     x1, jtab+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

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

Lp384_jscalarmuldouble_VARIABLE_TIME_mainloop:
        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jdouble)

        add     x0, digq
        ldrsb   x1, [x0, j]
        cbz     x1, Lp384_jscalarmuldouble_VARIABLE_TIME_skipq
        add     x0, atab
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_addchk)
Lp384_jscalarmuldouble_VARIABLE_TIME_skipq:

        add     x0, digg
        ldrsb   x1, [x0, j]
        cbz     x1, Lp384_jscalarmuldouble_VARIABLE_TIME_skipg
        mov     x0, gtab
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_addchk)
Lp384_jscalarmuldouble_VARIABLE_TIME_skipg:

        subs    j, j, #1
        bcs     Lp384_jscalarmuldouble_VARIABLE_TIME_mainloop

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

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^384. X0 points at the
// output, 385 signed bytes d_0, ..., d_384; X1 at k as 7 words, the top one
// zero; X2 is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_recode)

Lp384_jscalarmuldouble_VARIABLE_TIME_recode:
        CFI_START
        mov     x3, #1
        lsl     x4, x3, x2
        sub     x5, x2, #1
        lsl     x5, x3, x5
        sub     x6, x4, #1
        ldr     x7, [x1]
        and     x7, x7, x6
        mov     x8, xzr

Lp384_jscalarmuldouble_VARIABLE_TIME_recode_loop:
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
        bne     Lp384_jscalarmuldouble_VARIABLE_TIME_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// X0 points at an affine table whose entry i (at X0 + 96 * i) is (2 * i + 1)
// times some point, X1 is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_addchk)

Lp384_jscalarmuldouble_VARIABLE_TIME_addchk:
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
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        ldp     x0, x1, [tmp_c+96]
        ldp     x2, x3, [tmp_c+112]
        ldp     x4, x5, [tmp_c+128]
        orr     x0, x0, x1
        orr     x2, x2, x3
        orr     x4, x4, x5
        orr     x0, x0, x2
        orr     x0, x0, x4
        cbnz    x0, Lp384_jscalarmuldouble_VARIABLE_TIME_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        add     x0, zz2_c
        add     x1, acc_c+96
        add     x2, acc_c+96
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)
        add     x0, zz3_c
        add     x1, zz2_c
        add     x2, acc_c+96
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)
        add     x0, zz2_c
        add     x1, tabent_c+48
        add     x2, zz3_c
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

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
        cbnz    x4, Lp384_jscalarmuldouble_VARIABLE_TIME_addchk_copy

        add     x0, acc_c
        add     x1, acc_c
        CFI_BL(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jdouble)
        b       Lp384_jscalarmuldouble_VARIABLE_TIME_addchk_end

Lp384_jscalarmuldouble_VARIABLE_TIME_addchk_copy:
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
Lp384_jscalarmuldouble_VARIABLE_TIME_addchk_end:
        CFI_POP1Z(x30)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_addchk)

// Local copies of the library subroutines p384_jadd, p384_jdouble,
// p384_jmixadd, bignum_inv_p384 and bignum_mul_p384, in that order.
// They are the same instructions as the library code, so the proofs use
// the library theorems for them.

// Copy of p384_jadd

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd:
        CFI_START
        CFI_DEC_SP(480)
        CFI_STACKSAVE2X(x19,x20,400,408)
        CFI_STACKSAVE2X(x21,x22,416,424)
        CFI_STACKSAVE2X(x23,x24,432,440)
        CFI_STACKSAVE2X(x25,x26,448,456)
        CFI_STACKSAVE2X(x27,x28,464,472)
        mov     x27, x1
        mov     x28, x2
        ldp     x3, x4, [x27, #96]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        subs    x9, x3, x6
        ldr     q1, [x27, #96]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x27, #112]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x27, #128]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [x28, #96]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x28, #112]
        ldp     x7, x8, [x28, #128]
        subs    x9, x3, x6
        ldr     q1, [x28, #96]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x28, #112]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x28, #128]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #304]
        stp     x1, x3, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x3, x4, [x28, #96]
        ldp     x5, x6, [x28, #112]
        ldp     x7, x8, [x28, #128]
        ldp     x9, x10, [x27, #48]
        ldp     x11, x12, [x27, #64]
        ldp     x13, x14, [x27, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x28, #96]
        umulh   x14, x4, x8
        ldr     q1, [x27, #48]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x28, #112]
        cinv    x17, x17, cc
        ldr     q3, [x27, #64]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x28, #128]
        adcs    x15, x15, x16
        ldr     q5, [x27, #80]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x28, #96]
        ldp     x19, x20, [x27, #48]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x28, #96]
        ldr     x17, [x28, #112]
        ldr     x19, [x27, #48]
        ldr     x20, [x27, #64]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x28, #104]
        ldp     x19, x20, [x27, #56]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x28, #120]
        ldp     x20, x21, [x27, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x28, #120]
        ldr     x19, [x28, #136]
        ldr     x20, [x27, #72]
        ldr     x21, [x27, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x28, #128]
        ldp     x2, x19, [x27, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #352]
        stp     x3, x2, [sp, #368]
        stp     x4, x5, [sp, #384]
        ldp     x3, x4, [x27, #96]
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        ldp     x9, x10, [x28, #48]
        ldp     x11, x12, [x28, #64]
        ldp     x13, x14, [x28, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x27, #96]
        umulh   x14, x4, x8
        ldr     q1, [x28, #48]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x27, #112]
        cinv    x17, x17, cc
        ldr     q3, [x28, #64]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x27, #128]
        adcs    x15, x15, x16
        ldr     q5, [x28, #80]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x27, #96]
        ldp     x19, x20, [x28, #48]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x27, #96]
        ldr     x17, [x27, #112]
        ldr     x19, [x28, #48]
        ldr     x20, [x28, #64]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x27, #104]
        ldp     x19, x20, [x28, #56]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x27, #120]
        ldp     x20, x21, [x28, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x27, #120]
        ldr     x19, [x27, #136]
        ldr     x20, [x28, #72]
        ldr     x21, [x28, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x27, #128]
        ldp     x2, x19, [x28, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [x28]
        ldp     x11, x12, [x28, #16]
        ldp     x13, x14, [x28, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #64]
        umulh   x14, x4, x8
        ldr     q1, [x28]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #80]
        cinv    x17, x17, cc
        ldr     q3, [x28, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #96]
        adcs    x15, x15, x16
        ldr     q5, [x28, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #64]
        ldp     x19, x20, [x28]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #64]
        ldr     x17, [sp, #80]
        ldr     x19, [x28]
        ldr     x20, [x28, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #72]
        ldp     x19, x20, [x28, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [x28, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        ldr     x20, [x28, #24]
        ldr     x21, [x28, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [x28, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x27]
        ldp     x11, x12, [x27, #16]
        ldp     x13, x14, [x27, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [x27]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [x27, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [x27, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [x27]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [x27]
        ldr     x20, [x27, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [x27, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x27, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [x27, #24]
        ldr     x21, [x27, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [x27, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        ldp     x11, x12, [sp, #128]
        ldp     x13, x14, [sp, #144]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #64]
        umulh   x14, x4, x8
        ldr     q1, [sp, #112]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #80]
        cinv    x17, x17, cc
        ldr     q3, [sp, #128]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #96]
        adcs    x15, x15, x16
        ldr     q5, [sp, #144]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #64]
        ldp     x19, x20, [sp, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #64]
        ldr     x17, [sp, #80]
        ldr     x19, [sp, #112]
        ldr     x20, [sp, #128]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #72]
        ldp     x19, x20, [sp, #120]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [sp, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        ldr     x20, [sp, #136]
        ldr     x21, [sp, #152]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [sp, #144]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [sp, #352]
        ldp     x11, x12, [sp, #368]
        ldp     x13, x14, [sp, #384]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [sp, #352]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [sp, #368]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [sp, #384]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [sp, #352]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [sp, #352]
        ldr     x20, [sp, #368]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [sp, #360]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [sp, #376]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [sp, #376]
        ldr     x21, [sp, #392]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [sp, #384]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #352]
        stp     x3, x2, [sp, #368]
        stp     x4, x5, [sp, #384]
        ldp     x5, x6, [sp, #160]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [sp, #288]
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
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x5, x6, [sp, #112]
        ldp     x4, x3, [sp, #352]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #128]
        ldp     x4, x3, [sp, #368]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #144]
        ldp     x4, x3, [sp, #384]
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
        stp     x5, x6, [sp, #112]
        stp     x7, x8, [sp, #128]
        stp     x9, x10, [sp, #144]
        ldp     x3, x4, [sp, #304]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        subs    x9, x3, x6
        ldr     q1, [sp, #304]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #320]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #336]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #208]
        stp     x1, x3, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #112]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        subs    x9, x3, x6
        ldr     q1, [sp, #112]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #128]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #144]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [sp, #256]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [sp, #272]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [sp, #288]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #256]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [sp, #256]
        ldr     x20, [sp, #272]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [sp, #264]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #280]
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #288]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #192]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [sp, #160]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [sp, #176]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [sp, #192]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #160]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [sp, #160]
        ldr     x20, [sp, #176]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [sp, #168]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [sp, #184]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #184]
        ldr     x21, [sp, #200]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #192]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #288]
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
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #160]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [sp, #288]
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
        stp     x5, x6, [sp, #208]
        stp     x7, x8, [sp, #224]
        stp     x9, x10, [sp, #240]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x27, #96]
        ldp     x11, x12, [x27, #112]
        ldp     x13, x14, [x27, #128]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [x27, #96]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [x27, #112]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [x27, #128]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [x27, #96]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [x27, #96]
        ldr     x20, [x27, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [x27, #104]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x27, #120]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [x27, #120]
        ldr     x21, [x27, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [x27, #128]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #160]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #176]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #192]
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
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #96]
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
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [sp, #352]
        ldp     x11, x12, [sp, #368]
        ldp     x13, x14, [sp, #384]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [sp, #352]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [sp, #368]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [sp, #384]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #352]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [sp, #352]
        ldr     x20, [sp, #368]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [sp, #360]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [sp, #376]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #376]
        ldr     x21, [sp, #392]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #384]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #208]
        stp     x3, x2, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x28, #96]
        ldp     x11, x12, [x28, #112]
        ldp     x13, x14, [x28, #128]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [x28, #96]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [x28, #112]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [x28, #128]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [x28, #96]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [x28, #96]
        ldr     x20, [x28, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [x28, #104]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x28, #120]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [x28, #120]
        ldr     x21, [x28, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [x28, #128]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x3, x4, [sp, #112]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #112]
        umulh   x14, x4, x8
        ldr     q1, [sp, #256]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #128]
        cinv    x17, x17, cc
        ldr     q3, [sp, #272]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #144]
        adcs    x15, x15, x16
        ldr     q5, [sp, #288]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #112]
        ldp     x19, x20, [sp, #256]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #112]
        ldr     x17, [sp, #128]
        ldr     x19, [sp, #256]
        ldr     x20, [sp, #272]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #120]
        ldp     x19, x20, [sp, #264]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #136]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #136]
        ldr     x19, [sp, #152]
        ldr     x20, [sp, #280]
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #144]
        ldp     x2, x19, [sp, #288]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #208]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #224]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #240]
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
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x24, x1, [x27, #96]
        ldp     x2, x3, [x27, #112]
        ldp     x4, x5, [x27, #128]
        orr     x20, x24, x1
        orr     x21, x2, x3
        orr     x22, x4, x5
        orr     x20, x20, x21
        orr     x20, x20, x22
        cmp     x20, xzr
        cset    x20, ne
        ldp     x6, x7, [x28, #96]
        ldp     x8, x9, [x28, #112]
        ldp     x10, x11, [x28, #128]
        orr     x21, x6, x7
        orr     x22, x8, x9
        orr     x23, x10, x11
        orr     x21, x21, x22
        orr     x21, x21, x23
        cmp     x21, xzr
        cset    x21, ne
        cmp     x21, x20
        ldp     x12, x13, [sp, #304]
        csel    x12, x24, x12, lo
        csel    x13, x1, x13, lo
        csel    x12, x6, x12, hi
        csel    x13, x7, x13, hi
        ldp     x14, x15, [sp, #320]
        csel    x14, x2, x14, lo
        csel    x15, x3, x15, lo
        csel    x14, x8, x14, hi
        csel    x15, x9, x15, hi
        ldp     x16, x17, [sp, #336]
        csel    x16, x4, x16, lo
        csel    x17, x5, x17, lo
        csel    x16, x10, x16, hi
        csel    x17, x11, x17, hi
        ldp     x20, x21, [x27]
        ldp     x24, x1, [sp, #64]
        csel    x24, x20, x24, lo
        csel    x1, x21, x1, lo
        ldp     x20, x21, [x28]
        csel    x24, x20, x24, hi
        csel    x1, x21, x1, hi
        ldp     x20, x21, [x27, #16]
        ldp     x2, x3, [sp, #80]
        csel    x2, x20, x2, lo
        csel    x3, x21, x3, lo
        ldp     x20, x21, [x28, #16]
        csel    x2, x20, x2, hi
        csel    x3, x21, x3, hi
        ldp     x20, x21, [x27, #32]
        ldp     x4, x5, [sp, #96]
        csel    x4, x20, x4, lo
        csel    x5, x21, x5, lo
        ldp     x20, x21, [x28, #32]
        csel    x4, x20, x4, hi
        csel    x5, x21, x5, hi
        ldp     x20, x21, [x27, #48]
        ldp     x6, x7, [sp, #256]
        csel    x6, x20, x6, lo
        csel    x7, x21, x7, lo
        ldp     x20, x21, [x28, #48]
        csel    x6, x20, x6, hi
        csel    x7, x21, x7, hi
        ldp     x20, x21, [x27, #64]
        ldp     x8, x9, [sp, #272]
        csel    x8, x20, x8, lo
        csel    x9, x21, x9, lo
        ldp     x20, x21, [x28, #64]
        csel    x8, x20, x8, hi
        csel    x9, x21, x9, hi
        ldp     x20, x21, [x27, #80]
        ldp     x10, x11, [sp, #288]
        csel    x10, x20, x10, lo
        csel    x11, x21, x11, lo
        ldp     x20, x21, [x28, #80]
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
        CFI_STACKLOAD2(x19,x20,400)
        CFI_STACKLOAD2(x21,x22,416)
        CFI_STACKLOAD2(x23,x24,432)
        CFI_STACKLOAD2(x25,x26,448)
        CFI_STACKLOAD2(x27,x28,464)
        CFI_INC_SP(480)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jadd)

// Copy of p384_jdouble

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jdouble)

Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jdouble:
        CFI_START
        CFI_DEC_SP(480)
        CFI_STACKSAVE2X(x19,x20,400,408)
        CFI_STACKSAVE2X(x21,x22,416,424)
        CFI_STACKSAVE2X(x23,x24,432,440)
        CFI_STACKSAVE2X(x25,x26,448,456)
        CFI_STACKSAVE2X(x27,x28,464,472)
        mov     x27, x0
        mov     x28, x1
        ldp     x3, x4, [x28, #96]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x28, #112]
        ldp     x7, x8, [x28, #128]
        subs    x9, x3, x6
        ldr     q1, [x28, #96]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x28, #112]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x28, #128]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [x28, #48]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x28, #64]
        ldp     x7, x8, [x28, #80]
        subs    x9, x3, x6
        ldr     q1, [x28, #48]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x28, #64]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x28, #80]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #112]
        stp     x1, x3, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x5, x6, [x28]
        ldp     x4, x3, [sp, #64]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x28, #16]
        ldp     x4, x3, [sp, #80]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x28, #32]
        ldp     x4, x3, [sp, #96]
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
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x5, x6, [x28]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x28, #16]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x28, #32]
        ldp     x4, x3, [sp, #96]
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
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [sp, #256]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [sp, #272]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [sp, #288]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [sp, #256]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [sp, #256]
        ldr     x20, [sp, #272]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [sp, #264]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [sp, #280]
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [sp, #288]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x5, x6, [x28, #48]
        ldp     x4, x3, [x28, #96]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x28, #64]
        ldp     x4, x3, [x28, #112]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x28, #80]
        ldp     x4, x3, [x28, #128]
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
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x3, x4, [sp, #160]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [sp, #192]
        subs    x9, x3, x6
        ldr     q1, [sp, #160]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #176]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #192]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #352]
        stp     x1, x3, [sp, #368]
        stp     x4, x5, [sp, #384]
        ldp     x3, x4, [x28]
        ldp     x5, x6, [x28, #16]
        ldp     x7, x8, [x28, #32]
        ldp     x9, x10, [sp, #112]
        ldp     x11, x12, [sp, #128]
        ldp     x13, x14, [sp, #144]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x28]
        umulh   x14, x4, x8
        ldr     q1, [sp, #112]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x28, #16]
        cinv    x17, x17, cc
        ldr     q3, [sp, #128]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x28, #32]
        adcs    x15, x15, x16
        ldr     q5, [sp, #144]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x28]
        ldp     x19, x20, [sp, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x28]
        ldr     x17, [x28, #16]
        ldr     x19, [sp, #112]
        ldr     x20, [sp, #128]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x28, #8]
        ldp     x19, x20, [sp, #120]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x28, #24]
        ldp     x20, x21, [sp, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x28, #24]
        ldr     x19, [x28, #40]
        ldr     x20, [sp, #136]
        ldr     x21, [sp, #152]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x28, #32]
        ldp     x2, x19, [sp, #144]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #208]
        stp     x3, x2, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #304]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        subs    x9, x3, x6
        ldr     q1, [sp, #304]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #320]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #336]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #256]
        stp     x1, x3, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x0, x1, [sp, #352]
        mov     x6, #0x00000000ffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #368]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #384]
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
        ldp     x8, x9, [sp, #208]
        ldp     x10, x11, [sp, #224]
        ldp     x12, x13, [sp, #240]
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
        stp     x0, x1, [sp, #352]
        stp     x2, x3, [sp, #368]
        stp     x4, x5, [sp, #384]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #96]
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
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x3, x4, [sp, #112]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        subs    x9, x3, x6
        ldr     q1, [sp, #112]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #128]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #144]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #256]
        stp     x1, x3, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x5, x6, [sp, #304]
        ldp     x4, x3, [sp, #112]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #320]
        ldp     x4, x3, [sp, #128]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #336]
        ldp     x4, x3, [sp, #144]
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
        stp     x5, x6, [x27, #96]
        stp     x7, x8, [x27, #112]
        stp     x9, x10, [x27, #128]
        ldp     x3, x4, [sp, #352]
        ldp     x5, x6, [sp, #368]
        ldp     x7, x8, [sp, #384]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #192]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #352]
        umulh   x14, x4, x8
        ldr     q1, [sp, #160]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #368]
        cinv    x17, x17, cc
        ldr     q3, [sp, #176]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #384]
        adcs    x15, x15, x16
        ldr     q5, [sp, #192]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [sp, #160]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #352]
        ldr     x17, [sp, #368]
        ldr     x19, [sp, #160]
        ldr     x20, [sp, #176]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #360]
        ldp     x19, x20, [sp, #168]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #376]
        ldp     x20, x21, [sp, #184]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #376]
        ldr     x19, [sp, #392]
        ldr     x20, [sp, #184]
        ldr     x21, [sp, #200]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #384]
        ldp     x2, x19, [sp, #192]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x1, x2, [sp, #208]
        ldp     x3, x4, [sp, #224]
        ldp     x5, x6, [sp, #240]
        lsl     x0, x1, #2
        ldp     x7, x8, [sp, #352]
        subs    x0, x0, x7
        extr    x1, x2, x1, #62
        sbcs    x1, x1, x8
        ldp     x7, x8, [sp, #368]
        extr    x2, x3, x2, #62
        sbcs    x2, x2, x7
        extr    x3, x4, x3, #62
        sbcs    x3, x3, x8
        extr    x4, x5, x4, #62
        ldp     x7, x8, [sp, #384]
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
        stp     x0, x1, [x27]
        stp     x2, x3, [x27, #16]
        stp     x4, x5, [x27, #32]
        ldp     x0, x1, [sp, #256]
        mov     x6, #0x00000000ffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #272]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #288]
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
        ldp     x8, x9, [sp, #304]
        ldp     x10, x11, [sp, #320]
        ldp     x12, x13, [sp, #336]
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
        stp     x0, x1, [x27, #48]
        stp     x2, x3, [x27, #64]
        stp     x4, x5, [x27, #80]
        CFI_STACKLOAD2(x19,x20,400)
        CFI_STACKLOAD2(x21,x22,416)
        CFI_STACKLOAD2(x23,x24,432)
        CFI_STACKLOAD2(x25,x26,448)
        CFI_STACKLOAD2(x27,x28,464)
        CFI_INC_SP(480)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jdouble)

// Copy of p384_jmixadd

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jmixadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jmixadd:
        CFI_START
        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,352,360)
        CFI_STACKSAVE2X(x21,x22,368,376)
        CFI_STACKSAVE2X(x23,x24,384,392)
        CFI_STACKSAVE2X(x25,x26,400,408)
        CFI_STACKSAVE2X(x27,x28,416,424)
        mov     x27, x1
        mov     x28, x2
        ldp     x3, x4, [x27, #96]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        subs    x9, x3, x6
        ldr     q1, [x27, #96]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x27, #112]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x27, #128]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [x27, #96]
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        ldp     x9, x10, [x28, #48]
        ldp     x11, x12, [x28, #64]
        ldp     x13, x14, [x28, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x27, #96]
        umulh   x14, x4, x8
        ldr     q1, [x28, #48]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x27, #112]
        cinv    x17, x17, cc
        ldr     q3, [x28, #64]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x27, #128]
        adcs    x15, x15, x16
        ldr     q5, [x28, #80]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x27, #96]
        ldp     x19, x20, [x28, #48]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x27, #96]
        ldr     x17, [x27, #112]
        ldr     x19, [x28, #48]
        ldr     x20, [x28, #64]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x27, #104]
        ldp     x19, x20, [x28, #56]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x27, #120]
        ldp     x20, x21, [x28, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x27, #120]
        ldr     x19, [x27, #136]
        ldr     x20, [x28, #72]
        ldr     x21, [x28, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x27, #128]
        ldp     x2, x19, [x28, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [x28]
        ldp     x11, x12, [x28, #16]
        ldp     x13, x14, [x28, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #64]
        umulh   x14, x4, x8
        ldr     q1, [x28]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #80]
        cinv    x17, x17, cc
        ldr     q3, [x28, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #96]
        adcs    x15, x15, x16
        ldr     q5, [x28, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #64]
        ldp     x19, x20, [x28]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #64]
        ldr     x17, [sp, #80]
        ldr     x19, [x28]
        ldr     x20, [x28, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #72]
        ldp     x19, x20, [x28, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [x28, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        ldr     x20, [x28, #24]
        ldr     x21, [x28, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [x28, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        ldp     x11, x12, [sp, #128]
        ldp     x13, x14, [sp, #144]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #64]
        umulh   x14, x4, x8
        ldr     q1, [sp, #112]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #80]
        cinv    x17, x17, cc
        ldr     q3, [sp, #128]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #96]
        adcs    x15, x15, x16
        ldr     q5, [sp, #144]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #64]
        ldp     x19, x20, [sp, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #64]
        ldr     x17, [sp, #80]
        ldr     x19, [sp, #112]
        ldr     x20, [sp, #128]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #72]
        ldp     x19, x20, [sp, #120]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [sp, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        ldr     x20, [sp, #136]
        ldr     x21, [sp, #152]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [sp, #144]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x5, x6, [sp, #160]
        ldp     x4, x3, [x27]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [x27, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [x27, #32]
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
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x5, x6, [sp, #112]
        ldp     x4, x3, [x27, #48]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #128]
        ldp     x4, x3, [x27, #64]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #144]
        ldp     x4, x3, [x27, #80]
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
        stp     x5, x6, [sp, #112]
        stp     x7, x8, [sp, #128]
        stp     x9, x10, [sp, #144]
        ldp     x3, x4, [sp, #304]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        subs    x9, x3, x6
        ldr     q1, [sp, #304]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #320]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #336]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #208]
        stp     x1, x3, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #112]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        subs    x9, x3, x6
        ldr     q1, [sp, #112]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #128]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #144]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [x27]
        ldp     x11, x12, [x27, #16]
        ldp     x13, x14, [x27, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [x27]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [x27, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [x27, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [x27]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [x27]
        ldr     x20, [x27, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [x27, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [x27, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [x27, #24]
        ldr     x21, [x27, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [x27, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #192]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [sp, #160]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [sp, #176]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [sp, #192]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #160]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [sp, #160]
        ldr     x20, [sp, #176]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [sp, #168]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [sp, #184]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #184]
        ldr     x21, [sp, #200]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #192]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #288]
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
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #160]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [sp, #288]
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
        stp     x5, x6, [sp, #208]
        stp     x7, x8, [sp, #224]
        stp     x9, x10, [sp, #240]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x27, #96]
        ldp     x11, x12, [x27, #112]
        ldp     x13, x14, [x27, #128]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [x27, #96]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [x27, #112]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [x27, #128]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [x27, #96]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [x27, #96]
        ldr     x20, [x27, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [x27, #104]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x27, #120]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [x27, #120]
        ldr     x21, [x27, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [x27, #128]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #160]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #176]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #192]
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
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #96]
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
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [x27, #48]
        ldp     x11, x12, [x27, #64]
        ldp     x13, x14, [x27, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [x27, #48]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [x27, #64]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [x27, #80]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [x27, #48]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [x27, #48]
        ldr     x20, [x27, #64]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [x27, #56]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [x27, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [x27, #72]
        ldr     x21, [x27, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [x27, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #208]
        stp     x3, x2, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #112]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #112]
        umulh   x14, x4, x8
        ldr     q1, [sp, #256]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #128]
        cinv    x17, x17, cc
        ldr     q3, [sp, #272]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #144]
        adcs    x15, x15, x16
        ldr     q5, [sp, #288]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #112]
        ldp     x19, x20, [sp, #256]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #112]
        ldr     x17, [sp, #128]
        ldr     x19, [sp, #256]
        ldr     x20, [sp, #272]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #120]
        ldp     x19, x20, [sp, #264]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #136]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #136]
        ldr     x19, [sp, #152]
        ldr     x20, [sp, #280]
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #144]
        ldp     x2, x19, [sp, #288]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #208]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #224]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #240]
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
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x24, x1, [x27, #96]
        ldp     x2, x3, [x27, #112]
        ldp     x4, x5, [x27, #128]
        orr     x6, x24, x1
        orr     x7, x2, x3
        orr     x8, x4, x5
        orr     x6, x6, x7
        orr     x6, x6, x8
        cmp     x6, xzr
        ldp     x24, x1, [sp, #64]
        ldp     x19, x20, [x28]
        csel    x24, x24, x19, ne
        csel    x1, x1, x20, ne
        ldp     x2, x3, [sp, #80]
        ldp     x19, x20, [x28, #16]
        csel    x2, x2, x19, ne
        csel    x3, x3, x20, ne
        ldp     x4, x5, [sp, #96]
        ldp     x19, x20, [x28, #32]
        csel    x4, x4, x19, ne
        csel    x5, x5, x20, ne
        ldp     x6, x7, [sp, #256]
        ldp     x19, x20, [x28, #48]
        csel    x6, x6, x19, ne
        csel    x7, x7, x20, ne
        ldp     x8, x9, [sp, #272]
        ldp     x19, x20, [x28, #64]
        csel    x8, x8, x19, ne
        csel    x9, x9, x20, ne
        ldp     x10, x11, [sp, #288]
        ldp     x19, x20, [x28, #80]
        csel    x10, x10, x19, ne
        csel    x11, x11, x20, ne
        ldp     x12, x13, [sp, #304]
        mov     x19, #1
        csel    x12, x12, x19, ne
        csel    x13, x13, xzr, ne
        ldp     x14, x15, [sp, #320]
        csel    x14, x14, xzr, ne
        csel    x15, x15, xzr, ne
        ldp     x16, x17, [sp, #336]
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
        CFI_STACKLOAD2(x19,x20,352)
        CFI_STACKLOAD2(x21,x22,368)
        CFI_STACKLOAD2(x23,x24,384)
        CFI_STACKLOAD2(x25,x26,400)
        CFI_STACKLOAD2(x27,x28,416)
        CFI_INC_SP(432)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_p384_jmixadd)

// Copy of bignum_inv_p384

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p384:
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
        mov     x10, #2048
        stp     xzr, x10, [sp, #192]
        stp     xzr, xzr, [sp, #208]
        stp     xzr, xzr, [sp, #224]
        mov     x21, #15
        mov     x22, #1
        b       Lp384_jscalarmuldouble_VARIABLE_TIME_inv_midloop
Lp384_jscalarmuldouble_VARIABLE_TIME_inv_loop:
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
Lp384_jscalarmuldouble_VARIABLE_TIME_inv_midloop:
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
        bne     Lp384_jscalarmuldouble_VARIABLE_TIME_inv_loop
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p384)

// Copy of bignum_mul_p384

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384:
        CFI_START
        CFI_PUSH2N(x19,x20,64)
        CFI_STACKSAVE2X(x21,x22,16,24)
        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldp     x9, x10, [x2]
        ldp     x11, x12, [x2, #16]
        ldp     x13, x14, [x2, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x1]
        umulh   x14, x4, x8
        ldr     q1, [x2]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x1, #16]
        cinv    x17, x17, cc
        ldr     q3, [x2, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x1, #32]
        adcs    x15, x15, x16
        ldr     q5, [x2, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x1]
        ldp     x19, x20, [x2]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x1]
        ldr     x17, [x1, #16]
        ldr     x19, [x2]
        ldr     x20, [x2, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x1, #8]
        ldp     x19, x20, [x2, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x1, #24]
        ldp     x20, x21, [x2, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x1, #24]
        ldr     x19, [x1, #40]
        ldr     x20, [x2, #24]
        ldr     x21, [x2, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x1, #32]
        ldp     x2, x19, [x2, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [x0]
        stp     x3, x2, [x0, #16]
        stp     x4, x5, [x0, #32]
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y, both in plain (non-Montgomery) form (6
// little-endian words each), 3072 bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table), 3072
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

.balign 16
S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table):

// 1 * G

        .quad   0x3a545e3872760ab7, 0x5502f25dbf55296c
        .quad   0x59f741e082542a38, 0x6e1d3b628ba79b98
        .quad   0x8eb1c71ef320ad74, 0xaa87ca22be8b0537
        .quad   0x7a431d7c90ea0e5f, 0x0a60b1ce1d7e819d
        .quad   0xe9da3113b5f0b8c0, 0xf8f41dbd289a147c
        .quad   0x5d9e98bf9292dc29, 0x3617de4a96262c6f

// 3 * G

        .quad   0x02d7e5c70500c831, 0xb408bbae5026580d
        .quad   0xbea4f240d3566da6, 0xcb9d3910202dcd06
        .quad   0x64793c7e5fdc7d98, 0x077a41d4606ffa14
        .quad   0xb65f28600a2f1df1, 0xc24abd6be4b5d298
        .quad   0xf7684c0edc111eac, 0x8520b41c85115aa5
        .quad   0x7d0bbe9602a9fc99, 0xc995f7ca0b0c4283

// 5 * G

        .quad   0x0abcdbc3836d84bc, 0x37882f4a1ca297e6
        .quad   0x4f6661cbe56583b0, 0xf208e51dbff98fc5
        .quad   0x573cac5ea025e467, 0x11de24a2c251c777
        .quad   0x184414abe6c1713a, 0x3177686d0ae8fb33
        .quad   0x8c986533b6901aeb, 0x284b447754d5dee8
        .quad   0x0f5837e90a00e7c5, 0x8fa696c77440f92d

// 7 * G

        .quad   0x040f05b48fb6d0e1, 0x8b05526f55b9ebb2
        .quad   0x2d58cc9dfa7b1c50, 0xad6fe997fbea5ffa
        .quad   0xf29f8ebf234edffe, 0x283c1d7365ce4788
        .quad   0x64664cdac512ef8c, 0x30d84ede32a78f9e
        .quad   0xd9c92cd01dbd2256, 0x1a61d867ed799729
        .quad   0xba52efdb8c169047, 0x9475c99061e41b88

// 9 * G

        .quad   0x5c55e4461079118b, 0xc388528bfee2b953
        .quad   0xc6cb1ee285fb6e21, 0x2216f7291e6fd3ba
        .quad   0xf1bf29b8b025b78f, 0x8f0a39a4049bcb3e
        .quad   0x262da4f9ac664af8, 0x9e743efedfd51b68
        .quad   0xb7678854aed9b302, 0x9a9b3d7ca3c400c6
        .quad   0x452c4a5322c3a979, 0x62c77e1438b601d6

// 11 * G

        .quad   0x26356f3b55b4ddd8, 0x4749b66e3afb81d6
        .quad   0x56c9fd14892d3f8c, 0x7fe935ed5837c374
        .quad   0xda1eeec2904816c5, 0x099056e27da7b998
        .quad   0x7d5dba8138c5e0bb, 0x5466d51263aaff35
        .quad   0x43ff93f41b52a325, 0x6fc4eed8dfc363fd
        .quad   0x688505544ac5e039, 0x2e4c0c234e30ab96

// 13 * G

        .quad   0xaaf1ca1e3b5cbce7, 0x9ee5f441abd99f1b
        .quad   0x6267bcd1f0f11c13, 0x9632bff9f01f873f
        .quad   0xafdaf5002ffcc6ab, 0xa567ba97b67aea5b
        .quad   0x6423a12736f429cc, 0x776bcb8272218a7d
        .quad   0x86329be057857d66, 0x5185595046932ec0
        .quad   0x644e4147af164ecc, 0xde1b38b3989f3318

// 15 * G

        .quad   0x4b88701a9606860b, 0xa849557a10b6383b
        .quad   0x5b21f9f7da7c4e9c, 0x22a94156fff01c20
        .quad   0x8cc15c11d8135255, 0xb3d13fc8b32b0105
        .quad   0x985d588d33f7bd62, 0x838d24f8b284af50
        .quad   0x84d1114373dfbfd9, 0xeebac4a11d749af4
        .quad   0x1b049b2536164b1b, 0x152919e7df9162a6

// 17 * G

        .quad   0xcaf3a9add9ffcc03, 0x17012a991af1f486
        .quad   0xdcc614e42e5805f8, 0x692befb0733b41e6
        .quad   0x00a5ebbcb13e1a32, 0x4099952208b48896
        .quad   0xfa650ef5e23b09a0, 0x04da4d2faa9680ec
        .quad   0x9b797d277f2388b3, 0x163ad3f8008ad0cd
        .quad   0x39474594af603598, 0x5ecf947778330598

// 19 * G

        .quad   0x9599e68713f5d41b, 0x59c8651060801c0e
        .quad   0x12390b430467aabf, 0xe07dbecca86cd9b0
        .quad   0x16858a211d750b77, 0x8d481dab912bc8ab
        .quad   0x6995b07e75e52245, 0x11ffba5608004e64
        .quad   0x594b32fd7adc0e8c, 0xb2291b68a1039aa0
        .quad   0x7be99f2a60669050, 0xa1592ff012146085

// 21 * G

        .quad   0x626b4c175eb77422, 0x46a37313df88fd64
        .quad   0xf9936136bf42cdb7, 0x606290985f8283f5
        .quad   0xc7817121057d46e1, 0x27935df4e25c6f47
        .quad   0x9d5606eb10c69f84, 0x2b6f8d9838ef0c13
        .quad   0x585d9c4e6c615b53, 0xa4f2d4aec079c6b7
        .quad   0x9ab1a3798d1e3524, 0x380a1a3b4898d4cd

// 23 * G

        .quad   0x1e555ebc684aac81, 0x84a900a91f7c4ab5
        .quad   0xa68749c30c7f9aa4, 0x22c0102fd4293a78
        .quad   0xe741a4a8000d5eb8, 0x3cb647a5df014c23
        .quad   0x79b65fea0d5a2b14, 0x09be21f6414b9be2
        .quad   0x7afbf0557ead6368, 0x6103c7b0218bc837
        .quad   0x4966f85ebdc18cb4, 0x28300479a8f88dd0

// 25 * G

        .quad   0x46f41be83716be9a, 0x31a8a58b3dcb2ca4
        .quad   0x555746bd28fda974, 0x07c4d76fab5ce0a3
        .quad   0x9ee9eb5267946762, 0xe4c6d5cb9183a670
        .quad   0xffaf54d7e6aac897, 0x09a957bbac49722c
        .quad   0x6280b8afe5d6a5a2, 0x5942e18d15922f20
        .quad   0xc0027f165dd74ca9, 0xa37245523aa57845

// 27 * G

        .quad   0x6b4eedfa23e2e546, 0x20761bc15898e1b0
        .quad   0x4acb49c0d7ba04e2, 0x08e3acaa2b4a8d3a
        .quad   0x3c316d5a82c8b705, 0x9c5fa2c13f418e62
        .quad   0x529fb56479f48752, 0x0ef2c4b2213f519b
        .quad   0x6f015651bd9218e3, 0x94fdf1b7da9e5955
        .quad   0x5afe81503cb7bf61, 0xf641de0cb075851a

// 29 * G

        .quad   0x977bb83b1eb1a373, 0xad69e407f57b1e27
        .quad   0xfa46d04f4d4dfca2, 0x6e0af4f41cbcde50
        .quad   0xd7b75810ce554ee5, 0xf1bc35f9656c6eea
        .quad   0x53e0d05ef28faf29, 0x3ffe8f5147848a0e
        .quad   0x531f70960a30e838, 0x8d7aec776d94fc70
        .quad   0xf733c547c0f2b3dc, 0x2458497a559bcdcc

// 31 * G

        .quad   0x0c8361dba9eb28b9, 0x061fa485bd1b8a65
        .quad   0x9d3993124d374e62, 0xc73e3336394c98c5
        .quad   0x04fcfa12c087d446, 0xf2e6f06f0ea533e8
        .quad   0x3152f5ba7852680c, 0x3e8802c6d2fc9ebf
        .quad   0x3fb0b9ac114251cd, 0x4a041a8651780d31
        .quad   0xf9e442612fcffbd1, 0x8f86e464c200bc46

// 33 * G

        .quad   0xaefd7fec482c802a, 0x631eaed97add3fe2
        .quad   0xaf246b3f70bec90d, 0x55492715879f54bd
        .quad   0xa92758f2773bb6c9, 0x38dbd58238c21bbc
        .quad   0x599a066726d333bb, 0xd3145ea7abbf4370
        .quad   0x7b86f2aba9bd9527, 0xeff54a716511f5f1
        .quad   0x12a77e148373d30f, 0x828c26694df81889

// 35 * G

        .quad   0x29e4ae10ae1410ea, 0xc998b7fd7b3813ca
        .quad   0x55a0270e5859145d, 0xc3675bf4f728f3ac
        .quad   0x9b9863d46535a5ab, 0x77c12dceca498ff9
        .quad   0x35747e089cbeef77, 0xc20c5f0bbef22673
        .quad   0x00487a48cee2b22c, 0x396e7fb8964f4304
        .quad   0xd302f0d0bd10269e, 0xeee351bc34276d3a

// 37 * G

        .quad   0x2a07272d05de389d, 0xe56ba2d9cafcb448
        .quad   0x41c36c0122a10654, 0xd850ac1e45c8fcb9
        .quad   0xfdb4300af2deaadc, 0x1221b1e1be96dfe8
        .quad   0x533ffb21939dd273, 0x5f4f2a9231bf6723
        .quad   0xb233124188d17ebb, 0x059953dd8965d97d
        .quad   0x1ad8460e2e216618, 0x50b225fa8a5ed838

// 39 * G

        .quad   0x15ac797ea8f8fedb, 0x4983e9bc8a47b24d
        .quad   0x35b72c15f264347c, 0x31c65d0bd2d3642c
        .quad   0x8224c2dcc11702de, 0x9bc6b65436262167
        .quad   0xc0979304abbcfcd4, 0x6ad799aed585d888
        .quad   0x22e5893043a248bf, 0xdba18218185770c7
        .quad   0x7147eed091efb368, 0x4482f093849864ec

// 41 * G

        .quad   0x10f3f39e87c76293, 0x077b05ca6a94f76d
        .quad   0x10d10234b609b8c7, 0x5185d456b279a184
        .quad   0x411a5ed920a88b09, 0x2ce37b2917ad0d5c
        .quad   0xcf8a7d7be2a7607e, 0x4dda48b4fa5d1dfd
        .quad   0x8208f6db859227bb, 0xbab5b7b88f803547
        .quad   0xdabde6f484adc04f, 0xbf27e3e07ba0ebb9

// 43 * G

        .quad   0x80dddc249a26a33d, 0xaa49a4148fbebc67
        .quad   0xaba8ddfa4745a605, 0x4de52ef9689a5eb5
        .quad   0xa5a2ff485cf5a64f, 0x9c3adb9111fe252c
        .quad   0x344000dc47355061, 0xdbae5b8175af7420
        .quad   0x4c69c4c0108a6a32, 0x69dcb8452f057663
        .quad   0x50b9f80b22b4829a, 0x83e8d95f813af4db

// 45 * G

        .quad   0xa5b68a56bbfef50f, 0xb03d491de84ea016
        .quad   0x258449c2e28cd17c, 0xadd9c644fd8393e3
        .quad   0x3bce43bec4f4609e, 0x6ce3bf11431d1d9c
        .quad   0x36dde9917c570471, 0x8105da32421e5cfe
        .quad   0x58d74fe2bc8777e0, 0x918800e37b4e4aa8
        .quad   0x7c76075539542abd, 0xc3325e274b23604e

// 47 * G

        .quad   0xd5254db0689a30fe, 0x21e9e8ccc22e6b2c
        .quad   0xe2a9530742a384f1, 0xc870bf64c76762c0
        .quad   0xa06f4ca5fa30e0bc, 0x1273f595eaba5df1
        .quad   0xcbdaf9963d58f4ce, 0xa7147a032edfc8b0
        .quad   0x13cce2421581486c, 0xa1afe32ae0ca83c2
        .quad   0xa0db552ca682b49f, 0x62737fc8fe0818cb

// 49 * G

        .quad   0x9da43e8e5a0e8cf2, 0x8828f5b191d03d1c
        .quad   0xdd74d976a4911734, 0x7486cc53003ed182
        .quad   0xf504f32fc1211afd, 0xa6c36459d1243ff7
        .quad   0x2e6ddb768c63b40a, 0x38a1bc0bc57b89f6
        .quad   0x22899f57821ad25b, 0x0bd72553fa3365b4
        .quad   0x1cebd105c28a71d0, 0x58279fcdf96c71d9

// 51 * G

        .quad   0xffe06fbae0068fb0, 0xa618a8cc08d1b992
        .quad   0x7126ed3b510b0341, 0x0b4a2a1247e8f2cc
        .quad   0xa86d2c9e23c2f5bc, 0x8bc6057da46fdafb
        .quad   0x6cb597b8e22c2ce9, 0x54c6d084dd6077f5
        .quad   0x42fed20299ce9705, 0x777fe7595994ae0d
        .quad   0xfbf2a22fd1f1985d, 0xfea19f27f6881a60

// 53 * G

        .quad   0x90903c9d776e9fa3, 0xff2ca2a90bdc08ac
        .quad   0x8f41cbe07c3e20b6, 0x88e935bdd5f169ba
        .quad   0x92288353932cf408, 0xa0e5cd10144167c5
        .quad   0xfc5c555ade9e587e, 0x0c9dcbea9d4197aa
        .quad   0xe7dbf0ae17f7fd0a, 0xd6396c943a16024e
        .quad   0xaa542f5c1e7ce4be, 0x120de79718d154fe

// 55 * G

        .quad   0x3bb25771ff2b4f85, 0x30d0a0e2e2ee7c87
        .quad   0xf22f519eeae1eb01, 0xf36d925a4f0112f5
        .quad   0x307d064e7750ab08, 0xa059cd75571b3507
        .quad   0xaec87aa569c8d6cc, 0xa880c76b8849bcd5
        .quad   0x0fa0147d878235aa, 0xfc311351556408ff
        .quad   0x026d8cebfcdfc32e, 0x40f6ae62c5a75f70

// 57 * G

        .quad   0x709d6a38b6ecb8bd, 0x07fd3823a2b10416
        .quad   0x78baa65996532279, 0x6c3eb8b272461fc7
        .quad   0x4f1cec9879cabece, 0x8654ddc7eb10d5a8
        .quad   0xb867bea8e3578549, 0x88d6dbd5abb99b51
        .quad   0x7d1d13d1aa1c7e40, 0x742599e648fd7ea4
        .quad   0x830567af763ec9d0, 0x3127066c11092e88

// 59 * G

        .quad   0xba77d70f99fe20b0, 0xbbf7b15b29f59772
        .quad   0xa2b93e41e5a75d8a, 0x91e7691569202b98
        .quad   0x4296f482176d1b01, 0xcc42cb6ad9f7161a
        .quad   0xda74d5345e24d63f, 0x182916746338781d
        .quad   0xc23168cdfb54deb9, 0xea4223f449e3895e
        .quad   0x91646e65069fa685, 0xbbd6bb6bad8516d3

// 61 * G

        .quad   0x5c24cc10bda2cc75, 0xb5e5a6d1fb4071db
        .quad   0xa92542dbf5872edc, 0x5f729644b4fa011f
        .quad   0x870b7900c1c47689, 0x0a12151e620a81a2
        .quad   0xa13e157ec5a3e83c, 0x84fb986767fb8c48
        .quad   0xcf6593451a9a0698, 0x4479d4c75bb1d9f1
        .quad   0xe15002475bc0a80c, 0x857c802960eaebb7

// 63 * G

        .quad   0xafd574f7e008f8af, 0x941560583def5431
        .quad   0x3c968cfbb83c8f7b, 0xac334769de358b33
        .quad   0x2cae508f5164ca6c, 0xb32e89eb942aab11
        .quad   0xc81abe0944e11e2c, 0x35daedff59e74a1a
        .quad   0x79cddd7a04990095, 0xa770fc48b73edc06
        .quad   0x24e2bf69603ffd5b, 0xb1e3ae7166d97103
