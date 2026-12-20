// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-521, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[9], point[27], bscalar[9]; output res[27]
//
// extern void p521_jscalarmuldouble_VARIABLE_TIME
//   (uint64_t res[static 27],
//    const uint64_t scalar[static 9],
//    const uint64_t point[static 27],
//    const uint64_t bscalar[static 9]);
//
// Input and output points are assumed to be in Jacobian form, as for
// p521_jscalarmul: each point argument is a triple (x,y,z) representing
// the affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. The coordinates of the input point are
// assumed to be fully reduced modulo p_521.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-521, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 576-bit numbers
// (they are reduced modulo n_521 first). If the result is the point at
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

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)

        .text
        .balign 4

// Size of individual field elements and points

#define NUMSIZE 72
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in callee-saved registers across the local subroutine
// calls

#define gtab x19
#define j x20
#define res x21

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition), zz2 and zz3 only
// there. Inside addchk the stack pointer is 16 lower because of the pushed
// return address, so those five also have "_c" versions with the offsets
// adjusted.

#define acc sp, #0
#define tmp sp, #216
#define tabent sp, #432
#define zz2 sp, #576
#define zz3 sp, #648

#define acc_c sp, #(16+0)
#define tmp_c sp, #(16+216)
#define tabent_c sp, #(16+432)
#define zz2_c sp, #(16+576)
#define zz3_c sp, #(16+648)

// The table of P, 3 * P, ..., 15 * P in affine form and the same points in
// Jacobian form, the prefix products of their z coordinates, and the
// temporaries used for the conversion to affine form: the running inverse
// and the inverse of the current z coordinate together with its square and
// cube. These four share the space of tabent, zz2 and zz3, which are only
// used in the main loop.

#define atab sp, #720
#define jtab sp, #1872
#define prodz sp, #3600
#define invp sp, #432
#define invz sp, #504
#define invz2 sp, #576
#define invz3 sp, #648

// The scalars reduced modulo n_521, which share the space of acc until they
// are recoded, and their wNAF digits (one signed byte per digit, 522 digits
// each), which share the space of jtab once the table is in affine form

#define scalarq sp, #0
#define scalarg sp, #72
#define digq sp, #1872
#define digg sp, #2394

#define NSPACE 4032

S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME):
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument, keep the "point" and "bscalar" ones
// in x22 and x23 for now, and point at the table of G multiples

        mov     res, x0
        mov     x22, x2
        mov     x23, x3

#if defined(__ELF__)
        adrp    gtab, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table)
        add     gtab, gtab, :lo12:S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table)
#else
        adrp    gtab, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table)@PAGE
        add     gtab, gtab, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table)@PAGEOFF
#endif

// Reduce the scalars modulo n_521, writing them to "scalarq" and "scalarg"

        add     x0, scalarq
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mod_n521_9)

        add     x0, scalarg
        mov     x1, x23
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mod_n521_9)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_521.
// The flags are "eq" in that case.

        ldp     x4, x5, [x22, #144]
        ldp     x6, x7, [x22, #160]
        ldp     x8, x9, [x22, #176]
        ldp     x10, x11, [x22, #192]
        ldr     x12, [x22, #208]
        orr     x13, x4, x5
        orr     x14, x6, x7
        orr     x15, x8, x9
        orr     x16, x10, x11
        orr     x13, x13, x14
        orr     x15, x15, x16
        orr     x13, x13, x15
        orr     x13, x13, x12
        cmp     x13, xzr

// Replace the reduced scalar by 0 in that case
        ldp     x13, x14, [scalarq]
        csel    x13, x13, xzr, ne
        csel    x14, x14, xzr, ne
        stp     x13, x14, [scalarq]
        ldp     x13, x14, [scalarq+16]
        csel    x13, x13, xzr, ne
        csel    x14, x14, xzr, ne
        stp     x13, x14, [scalarq+16]
        ldp     x13, x14, [scalarq+32]
        csel    x13, x13, xzr, ne
        csel    x14, x14, xzr, ne
        stp     x13, x14, [scalarq+32]
        ldp     x13, x14, [scalarq+48]
        csel    x13, x13, xzr, ne
        csel    x14, x14, xzr, ne
        stp     x13, x14, [scalarq+48]
        ldr     x13, [scalarq+64]
        csel    x13, x13, xzr, ne
        str     x13, [scalarq+64]

// Set the first Jacobian table entry to the point, or to G with z = 1

        add     x15, jtab
        ldp     x13, x14, [x22]
        ldp     x16, x17, [gtab]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15]
        ldp     x13, x14, [x22, #16]
        ldp     x16, x17, [gtab, #16]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #16]
        ldp     x13, x14, [x22, #32]
        ldp     x16, x17, [gtab, #32]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #32]
        ldp     x13, x14, [x22, #48]
        ldp     x16, x17, [gtab, #48]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #48]
        ldp     x13, x14, [x22, #64]
        ldp     x16, x17, [gtab, #64]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #64]
        ldp     x13, x14, [x22, #80]
        ldp     x16, x17, [gtab, #80]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #80]
        ldp     x13, x14, [x22, #96]
        ldp     x16, x17, [gtab, #96]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #96]
        ldp     x13, x14, [x22, #112]
        ldp     x16, x17, [gtab, #112]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #112]
        ldp     x13, x14, [x22, #128]
        ldp     x16, x17, [gtab, #128]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #128]
        mov     x16, #1
        csel    x4, x4, x16, ne
        csel    x5, x5, xzr, ne
        csel    x6, x6, xzr, ne
        csel    x7, x7, xzr, ne
        csel    x8, x8, xzr, ne
        csel    x9, x9, xzr, ne
        csel    x10, x10, xzr, ne
        csel    x11, x11, xzr, ne
        csel    x12, x12, xzr, ne
        stp     x4, x5, [x15, #144]
        stp     x6, x7, [x15, #160]
        stp     x8, x9, [x15, #176]
        stp     x10, x11, [x15, #192]
        str     x12, [x15, #208]

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_521, none of these additions is exceptional.

        add     x0, tmp
        add     x1, jtab
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble)

        add     x0, jtab+JACSIZE*1
        add     x1, jtab
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

        add     x0, jtab+JACSIZE*2
        add     x1, jtab+JACSIZE*1
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

        add     x0, jtab+JACSIZE*3
        add     x1, jtab+JACSIZE*2
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

        add     x0, jtab+JACSIZE*4
        add     x1, jtab+JACSIZE*3
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

        add     x0, jtab+JACSIZE*5
        add     x1, jtab+JACSIZE*4
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

        add     x0, jtab+JACSIZE*6
        add     x1, jtab+JACSIZE*5
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

        add     x0, jtab+JACSIZE*7
        add     x1, jtab+JACSIZE*6
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 6 (modular multiplications).

        add     x0, prodz
        add     x1, jtab+2*NUMSIZE
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, prodz+NUMSIZE*1
        add     x1, prodz
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, prodz+NUMSIZE*2
        add     x1, prodz+NUMSIZE*1
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, prodz+NUMSIZE*3
        add     x1, prodz+NUMSIZE*2
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, prodz+NUMSIZE*4
        add     x1, prodz+NUMSIZE*3
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, prodz+NUMSIZE*5
        add     x1, prodz+NUMSIZE*4
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Invert the full product z_0 * ... * z_7, computed in "invz", into "invp"

        add     x0, invz
        add     x1, prodz+NUMSIZE*5
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invp
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p521)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert the table entry, x / z_k^2 and y / z_k^3.
// Finally convert the entry 0 the same way using invp = 1 / z_0.

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*5
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Convert entry 7

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*7
        add     x1, jtab+JACSIZE*7
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*7+NUMSIZE
        add     x1, jtab+JACSIZE*7+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*4
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Convert entry 6

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*6
        add     x1, jtab+JACSIZE*6
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*6+NUMSIZE
        add     x1, jtab+JACSIZE*6+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Convert entry 5

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*5
        add     x1, jtab+JACSIZE*5
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*5+NUMSIZE
        add     x1, jtab+JACSIZE*5+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Convert entry 4

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*4
        add     x1, jtab+JACSIZE*4
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*4+NUMSIZE
        add     x1, jtab+JACSIZE*4+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Convert entry 3

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*3
        add     x1, jtab+JACSIZE*3
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*3+NUMSIZE
        add     x1, jtab+JACSIZE*3+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz
        add     x1, invp
        add     x2, prodz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Convert entry 2

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*2
        add     x1, jtab+JACSIZE*2
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*2+NUMSIZE
        add     x1, jtab+JACSIZE*2+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz
        add     x1, invp
        add     x2, jtab+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Convert entry 1

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*1
        add     x1, jtab+JACSIZE*1
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+AFFSIZE*1+NUMSIZE
        add     x1, jtab+JACSIZE*1+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Convert entry 0

        add     x0, invz2
        add     x1, invp
        add     x2, invp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, invz3
        add     x1, invz2
        add     x2, invp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab
        add     x1, jtab
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, atab+NUMSIZE
        add     x1, jtab+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        add     x0, digq
        add     x1, scalarq
        mov     x2, #5
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_recode)

        add     x0, digg
        add     x1, scalarg
        mov     x2, #7
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_recode)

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
        stp     xzr, xzr, [acc+144]
        stp     xzr, xzr, [acc+160]
        stp     xzr, xzr, [acc+176]
        stp     xzr, xzr, [acc+192]
        str     xzr, [acc+208]

// Main loop over the digit positions from the top, j = 521, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions.

        mov     j, #521

Lp521_jscalarmuldouble_VARIABLE_TIME_mainloop:
        add     x0, acc
        add     x1, acc
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble)

        add     x0, digq
        ldrsb   x1, [x0, j]
        cbz     x1, Lp521_jscalarmuldouble_VARIABLE_TIME_skipq
        add     x0, atab
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_skipq:

        add     x0, digg
        ldrsb   x1, [x0, j]
        cbz     x1, Lp521_jscalarmuldouble_VARIABLE_TIME_skipg
        mov     x0, gtab
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_skipg:

        subs    j, j, #1
        bcs     Lp521_jscalarmuldouble_VARIABLE_TIME_mainloop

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
        ldp     x0, x1, [acc+144]
        stp     x0, x1, [res, #144]
        ldp     x0, x1, [acc+160]
        stp     x0, x1, [res, #160]
        ldp     x0, x1, [acc+176]
        stp     x0, x1, [res, #176]
        ldp     x0, x1, [acc+192]
        stp     x0, x1, [res, #192]
        ldr     x0, [acc+208]
        str     x0, [res, #208]

// Restore stack and registers and return

        CFI_INC_SP(NSPACE)
        CFI_POP2(x23,x30)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^521. X0 points at the
// output, 522 signed bytes d_0, ..., d_521; X1 at k as 9 words; X2 is the
// width w (2 <= w <= 8). The digits are each zero or odd with
// |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of the
// remaining number (between 0 and 2^w) is kept: if it is odd the digit is
// its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise the
// digit is 0; then it is halved and the next bit of k added at the top.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_recode)

Lp521_jscalarmuldouble_VARIABLE_TIME_recode:
        CFI_START
        mov     x3, #1
        lsl     x4, x3, x2
        sub     x5, x2, #1
        lsl     x5, x3, x5
        sub     x6, x4, #1
        ldr     x7, [x1]
        and     x7, x7, x6
        mov     x8, xzr
Lp521_jscalarmuldouble_VARIABLE_TIME_recode_loop:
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
        cmp     x8, #522
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// X0 points at an affine table whose entry i (at X0 + 144 * i) is (2 * i + 1)
// times some point, X1 is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_addchk)

Lp521_jscalarmuldouble_VARIABLE_TIME_addchk:
        CFI_START
        CFI_PUSH1Z(x30)

// Point at the table entry, X0 + 144 * (|d| >> 1)

        cmp     x1, xzr
        cneg    x2, x1, mi
        lsr     x2, x2, #1
        add     x2, x2, x2, lsl #3
        add     x0, x0, x2, lsl #4

// Copy it to "tabent", with y replaced by p_521 - y if d < 0. Since y is
// at most p_521 = 2^521 - 1, p_521 - y is y with its 521 bits complemented,
// i.e. the XOR of the low 8 words with the mask m = -1 (if d < 0, else 0)
// and of the top one with m AND 0x1FF.

        add     x15, tabent_c
        ldp     x2, x3, [x0]
        stp     x2, x3, [x15]
        ldp     x2, x3, [x0, #16]
        stp     x2, x3, [x15, #16]
        ldp     x2, x3, [x0, #32]
        stp     x2, x3, [x15, #32]
        ldp     x2, x3, [x0, #48]
        stp     x2, x3, [x15, #48]
        ldr     x2, [x0, #64]
        str     x2, [x15, #64]
        asr     x4, x1, #63
        ldp     x2, x3, [x0, #72]
        eor     x2, x2, x4
        eor     x3, x3, x4
        stp     x2, x3, [x15, #72]
        ldp     x2, x3, [x0, #88]
        eor     x2, x2, x4
        eor     x3, x3, x4
        stp     x2, x3, [x15, #88]
        ldp     x2, x3, [x0, #104]
        eor     x2, x2, x4
        eor     x3, x3, x4
        stp     x2, x3, [x15, #104]
        ldp     x2, x3, [x0, #120]
        eor     x2, x2, x4
        eor     x3, x3, x4
        stp     x2, x3, [x15, #120]
        ldr     x2, [x0, #136]
        and     x4, x4, #0x1ff
        eor     x2, x2, x4
        str     x2, [x15, #136]

// Mixed addition tmp := acc + tabent

        add     x0, tmp_c
        add     x1, acc_c
        add     x2, tabent_c
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        ldp     x0, x1, [tmp_c+144]
        ldp     x2, x3, [tmp_c+160]
        ldp     x4, x5, [tmp_c+176]
        ldp     x6, x7, [tmp_c+192]
        ldr     x8, [tmp_c+208]
        orr     x9, x0, x1
        orr     x10, x2, x3
        orr     x11, x4, x5
        orr     x12, x6, x7
        orr     x9, x9, x10
        orr     x11, x11, x12
        orr     x9, x9, x11
        orr     x9, x9, x8
        cbnz    x9, Lp521_jscalarmuldouble_VARIABLE_TIME_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        add     x0, zz2_c
        add     x1, acc_c+144
        add     x2, acc_c+144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, zz3_c
        add     x1, zz2_c
        add     x2, acc_c+144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x0, zz2_c
        add     x1, tabent_c+72
        add     x2, zz3_c
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

        add     x5, zz2_c
        add     x6, acc_c+72
        ldp     x0, x1, [x5]
        ldp     x2, x3, [x6]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x4, x0, x1
        ldp     x0, x1, [x5, #16]
        ldp     x2, x3, [x6, #16]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [x5, #32]
        ldp     x2, x3, [x6, #32]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [x5, #48]
        ldp     x2, x3, [x6, #48]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldr     x0, [x5, #64]
        ldr     x2, [x6, #64]
        eor     x0, x0, x2
        orr     x4, x4, x0
        cbnz    x4, Lp521_jscalarmuldouble_VARIABLE_TIME_addchk_copy

        add     x0, acc_c
        add     x1, acc_c
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble)
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_addchk_end

Lp521_jscalarmuldouble_VARIABLE_TIME_addchk_copy:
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
        ldp     x0, x1, [tmp_c+144]
        stp     x0, x1, [acc_c+144]
        ldp     x0, x1, [tmp_c+160]
        stp     x0, x1, [acc_c+160]
        ldp     x0, x1, [tmp_c+176]
        stp     x0, x1, [acc_c+176]
        ldp     x0, x1, [tmp_c+192]
        stp     x0, x1, [acc_c+192]
        ldr     x0, [tmp_c+208]
        str     x0, [acc_c+208]
Lp521_jscalarmuldouble_VARIABLE_TIME_addchk_end:
        CFI_POP1Z(x30)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_addchk)

// ----------------------------------------------------------------------------
// Local copies of subroutines, complete clones (with their own local field
// operations), identical to the library code except for the labels
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mod_n521_9)

Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mod_n521_9:
        CFI_START
        ldr     x14, [x1, #64]
        lsr     x15, x14, #9
        add     x15, x15, #1
        movz    x2, #0x9bf7
        movk    x2, #0x6ec7, lsl #16
        movk    x2, #0x48e1, lsl #32
        movk    x2, #0x4490, lsl #48
        mul     x6, x2, x15
        movz    x3, #0xb851
        movk    x3, #0x7663, lsl #16
        movk    x3, #0x3647, lsl #32
        movk    x3, #0xc44a, lsl #48
        mul     x7, x3, x15
        movz    x4, #0x5a2f
        movk    x4, #0x08f6, lsl #16
        movk    x4, #0xfeb7, lsl #32
        movk    x4, #0x8033, lsl #48
        mul     x8, x4, x15
        movz    x5, #0x6994
        movk    x5, #0x40d0, lsl #16
        movk    x5, #0x787c, lsl #32
        movk    x5, #0xae79, lsl #48
        mul     x9, x5, x15
        lsl     x10, x15, #2
        add     x10, x10, x15
        umulh   x13, x2, x15
        adds    x7, x7, x13
        umulh   x13, x3, x15
        adcs    x8, x8, x13
        umulh   x13, x4, x15
        adcs    x9, x9, x13
        umulh   x13, x5, x15
        adc     x10, x10, x13
        ldp     x12, x13, [x1]
        adds    x6, x6, x12
        adcs    x7, x7, x13
        ldp     x12, x13, [x1, #16]
        adcs    x8, x8, x12
        adcs    x9, x9, x13
        ldp     x13, x11, [x1, #32]
        adcs    x10, x10, x13
        adcs    x11, x11, xzr
        ldp     x12, x13, [x1, #48]
        adcs    x12, x12, xzr
        adcs    x13, x13, xzr
        orr     x14, x14, #~0x1FF
        adcs    x14, x14, xzr
        csetm   x15, cc
        and     x2, x2, x15
        subs    x6, x6, x2
        and     x3, x3, x15
        sbcs    x7, x7, x3
        and     x4, x4, x15
        sbcs    x8, x8, x4
        and     x5, x5, x15
        sbcs    x9, x9, x5
        mov     x2, #5
        and     x2, x2, x15
        sbcs    x10, x10, x2
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbc     x14, x14, xzr
        and     x14, x14, #0x1FF
        stp     x6, x7, [x0]
        stp     x8, x9, [x0, #16]
        stp     x10, x11, [x0, #32]
        stp     x12, x13, [x0, #48]
        str     x14, [x0, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mod_n521_9)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_PUSH2(x27,x28)
        CFI_PUSH2(x29,x30)
        CFI_DEC_SP(512)
        mov     x27, x0
        mov     x28, x1
        add     x0, sp, #0
        add     x1, x28, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_sqr_p521)
        add     x0, sp, #72
        add     x1, x28, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_sqr_p521)
        cmp     xzr, xzr
        ldp     x5, x6, [x28, #0]
        ldp     x4, x3, [sp, #0]
        adcs    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x28, #16]
        ldp     x4, x3, [sp, #16]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x28, #32]
        ldp     x4, x3, [sp, #32]
        adcs    x9, x9, x4
        adcs    x10, x10, x3
        ldp     x11, x12, [x28, #48]
        ldp     x4, x3, [sp, #48]
        adcs    x11, x11, x4
        adcs    x12, x12, x3
        ldr     x13, [x28, #64]
        ldr     x4, [sp, #64]
        adc     x13, x13, x4
        subs    x4, x13, #512
        csetm   x4, hs
        sbcs    x5, x5, xzr
        and     x4, x4, #0x200
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbcs    x10, x10, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbc     x13, x13, x4
        stp     x5, x6, [sp, #360]
        stp     x7, x8, [sp, #376]
        stp     x9, x10, [sp, #392]
        stp     x11, x12, [sp, #408]
        str     x13, [sp, #424]
        ldp     x5, x6, [x28, #0]
        ldp     x4, x3, [sp, #0]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x28, #16]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x28, #32]
        ldp     x4, x3, [sp, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        ldp     x11, x12, [x28, #48]
        ldp     x4, x3, [sp, #48]
        sbcs    x11, x11, x4
        sbcs    x12, x12, x3
        ldr     x13, [x28, #64]
        ldr     x4, [sp, #64]
        sbcs    x13, x13, x4
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbcs    x10, x10, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        and     x13, x13, #0x1ff
        stp     x5, x6, [sp, #288]
        stp     x7, x8, [sp, #304]
        stp     x9, x10, [sp, #320]
        stp     x11, x12, [sp, #336]
        str     x13, [sp, #352]
        add     x0, sp, #144
        add     x1, sp, #360
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_mul_p521)
        cmp     xzr, xzr
        ldp     x5, x6, [x28, #72]
        ldp     x4, x3, [x28, #144]
        adcs    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x28, #88]
        ldp     x4, x3, [x28, #160]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x28, #104]
        ldp     x4, x3, [x28, #176]
        adcs    x9, x9, x4
        adcs    x10, x10, x3
        ldp     x11, x12, [x28, #120]
        ldp     x4, x3, [x28, #192]
        adcs    x11, x11, x4
        adcs    x12, x12, x3
        ldr     x13, [x28, #136]
        ldr     x4, [x28, #208]
        adc     x13, x13, x4
        subs    x4, x13, #512
        csetm   x4, hs
        sbcs    x5, x5, xzr
        and     x4, x4, #0x200
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbcs    x10, x10, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbc     x13, x13, x4
        stp     x5, x6, [sp, #360]
        stp     x7, x8, [sp, #376]
        stp     x9, x10, [sp, #392]
        stp     x11, x12, [sp, #408]
        str     x13, [sp, #424]
        add     x0, sp, #432
        add     x1, sp, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_sqr_p521)
        add     x0, sp, #216
        add     x1, x28, #0
        add     x2, sp, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_mul_p521)
        add     x0, sp, #288
        add     x1, sp, #360
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_sqr_p521)
        ldp     x6, x7, [sp, #216]
        mov     x1, #12
        mul     x3, x1, x6
        mul     x4, x1, x7
        umulh   x6, x1, x6
        adds    x4, x4, x6
        umulh   x7, x1, x7
        ldp     x8, x9, [sp, #232]
        mul     x5, x1, x8
        mul     x6, x1, x9
        umulh   x8, x1, x8
        adcs    x5, x5, x7
        umulh   x9, x1, x9
        adcs    x6, x6, x8
        ldp     x10, x11, [sp, #248]
        mul     x7, x1, x10
        mul     x8, x1, x11
        umulh   x10, x1, x10
        adcs    x7, x7, x9
        umulh   x11, x1, x11
        adcs    x8, x8, x10
        ldp     x12, x13, [sp, #264]
        mul     x9, x1, x12
        mul     x10, x1, x13
        umulh   x12, x1, x12
        adcs    x9, x9, x11
        umulh   x13, x1, x13
        adcs    x10, x10, x12
        ldr     x14, [sp, #280]
        mul     x11, x1, x14
        adc     x11, x11, x13
        mov     x1, #9
        ldp     x20, x21, [sp, #432]
        mvn     x20, x20
        mul     x0, x1, x20
        umulh   x20, x1, x20
        adds    x3, x3, x0
        mvn     x21, x21
        mul     x0, x1, x21
        umulh   x21, x1, x21
        adcs    x4, x4, x0
        ldp     x22, x23, [sp, #448]
        mvn     x22, x22
        mul     x0, x1, x22
        umulh   x22, x1, x22
        adcs    x5, x5, x0
        mvn     x23, x23
        mul     x0, x1, x23
        umulh   x23, x1, x23
        adcs    x6, x6, x0
        ldp     x17, x19, [sp, #464]
        mvn     x17, x17
        mul     x0, x1, x17
        umulh   x17, x1, x17
        adcs    x7, x7, x0
        mvn     x19, x19
        mul     x0, x1, x19
        umulh   x19, x1, x19
        adcs    x8, x8, x0
        ldp     x2, x16, [sp, #480]
        mvn     x2, x2
        mul     x0, x1, x2
        umulh   x2, x1, x2
        adcs    x9, x9, x0
        mvn     x16, x16
        mul     x0, x1, x16
        umulh   x16, x1, x16
        adcs    x10, x10, x0
        ldr     x0, [sp, #496]
        eor     x0, x0, #0x1ff
        mul     x0, x1, x0
        adc     x11, x11, x0
        adds    x4, x4, x20
        adcs    x5, x5, x21
        and     x15, x4, x5
        adcs    x6, x6, x22
        and     x15, x15, x6
        adcs    x7, x7, x23
        and     x15, x15, x7
        adcs    x8, x8, x17
        and     x15, x15, x8
        adcs    x9, x9, x19
        and     x15, x15, x9
        adcs    x10, x10, x2
        and     x15, x15, x10
        adc     x11, x11, x16
        lsr     x12, x11, #9
        orr     x11, x11, #0xfffffffffffffe00
        cmp     xzr, xzr
        adcs    xzr, x3, x12
        adcs    xzr, x15, xzr
        adcs    xzr, x11, xzr
        adcs    x3, x3, x12
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adc     x11, x11, xzr
        and     x11, x11, #0x1ff
        stp     x3, x4, [sp, #432]
        stp     x5, x6, [sp, #448]
        stp     x7, x8, [sp, #464]
        stp     x9, x10, [sp, #480]
        str     x11, [sp, #496]
        ldp     x5, x6, [sp, #288]
        ldp     x4, x3, [sp, #0]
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
        ldp     x11, x12, [sp, #336]
        ldp     x4, x3, [sp, #48]
        sbcs    x11, x11, x4
        sbcs    x12, x12, x3
        ldr     x13, [sp, #352]
        ldr     x4, [sp, #64]
        sbcs    x13, x13, x4
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbcs    x10, x10, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        and     x13, x13, #0x1ff
        stp     x5, x6, [sp, #360]
        stp     x7, x8, [sp, #376]
        stp     x9, x10, [sp, #392]
        stp     x11, x12, [sp, #408]
        str     x13, [sp, #424]
        add     x0, sp, #288
        add     x1, sp, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_sqr_p521)
        ldp     x5, x6, [sp, #360]
        ldp     x4, x3, [sp, #72]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #376]
        ldp     x4, x3, [sp, #88]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #392]
        ldp     x4, x3, [sp, #104]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        ldp     x11, x12, [sp, #408]
        ldp     x4, x3, [sp, #120]
        sbcs    x11, x11, x4
        sbcs    x12, x12, x3
        ldr     x13, [sp, #424]
        ldr     x4, [sp, #136]
        sbcs    x13, x13, x4
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbcs    x10, x10, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        and     x13, x13, #0x1ff
        stp     x5, x6, [x27, #144]
        stp     x7, x8, [x27, #160]
        stp     x9, x10, [x27, #176]
        stp     x11, x12, [x27, #192]
        str     x13, [x27, #208]
        add     x0, sp, #360
        add     x1, sp, #432
        add     x2, sp, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_mul_p521)
        ldp     x6, x7, [sp, #216]
        lsl     x3, x6, #2
        extr    x4, x7, x6, #62
        ldp     x8, x9, [sp, #232]
        extr    x5, x8, x7, #62
        extr    x6, x9, x8, #62
        ldp     x10, x11, [sp, #248]
        extr    x7, x10, x9, #62
        extr    x8, x11, x10, #62
        ldp     x12, x13, [sp, #264]
        extr    x9, x12, x11, #62
        extr    x10, x13, x12, #62
        ldr     x14, [sp, #280]
        extr    x11, x14, x13, #62
        ldp     x0, x1, [sp, #432]
        mvn     x0, x0
        adds    x3, x3, x0
        sbcs    x4, x4, x1
        ldp     x0, x1, [sp, #448]
        sbcs    x5, x5, x0
        and     x15, x4, x5
        sbcs    x6, x6, x1
        and     x15, x15, x6
        ldp     x0, x1, [sp, #464]
        sbcs    x7, x7, x0
        and     x15, x15, x7
        sbcs    x8, x8, x1
        and     x15, x15, x8
        ldp     x0, x1, [sp, #480]
        sbcs    x9, x9, x0
        and     x15, x15, x9
        sbcs    x10, x10, x1
        and     x15, x15, x10
        ldr     x0, [sp, #496]
        eor     x0, x0, #0x1ff
        adc     x11, x11, x0
        lsr     x12, x11, #9
        orr     x11, x11, #0xfffffffffffffe00
        cmp     xzr, xzr
        adcs    xzr, x3, x12
        adcs    xzr, x15, xzr
        adcs    xzr, x11, xzr
        adcs    x3, x3, x12
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adc     x11, x11, xzr
        and     x11, x11, #0x1ff
        stp     x3, x4, [x27, #0]
        stp     x5, x6, [x27, #16]
        stp     x7, x8, [x27, #32]
        stp     x9, x10, [x27, #48]
        str     x11, [x27, #64]
        ldp     x6, x7, [sp, #360]
        lsl     x3, x6, #1
        adds    x3, x3, x6
        extr    x4, x7, x6, #63
        adcs    x4, x4, x7
        ldp     x8, x9, [sp, #376]
        extr    x5, x8, x7, #63
        adcs    x5, x5, x8
        extr    x6, x9, x8, #63
        adcs    x6, x6, x9
        ldp     x10, x11, [sp, #392]
        extr    x7, x10, x9, #63
        adcs    x7, x7, x10
        extr    x8, x11, x10, #63
        adcs    x8, x8, x11
        ldp     x12, x13, [sp, #408]
        extr    x9, x12, x11, #63
        adcs    x9, x9, x12
        extr    x10, x13, x12, #63
        adcs    x10, x10, x13
        ldr     x14, [sp, #424]
        extr    x11, x14, x13, #63
        adc     x11, x11, x14
        ldp     x20, x21, [sp, #288]
        mvn     x20, x20
        lsl     x0, x20, #3
        adds    x3, x3, x0
        mvn     x21, x21
        extr    x0, x21, x20, #61
        adcs    x4, x4, x0
        ldp     x22, x23, [sp, #304]
        mvn     x22, x22
        extr    x0, x22, x21, #61
        adcs    x5, x5, x0
        and     x15, x4, x5
        mvn     x23, x23
        extr    x0, x23, x22, #61
        adcs    x6, x6, x0
        and     x15, x15, x6
        ldp     x20, x21, [sp, #320]
        mvn     x20, x20
        extr    x0, x20, x23, #61
        adcs    x7, x7, x0
        and     x15, x15, x7
        mvn     x21, x21
        extr    x0, x21, x20, #61
        adcs    x8, x8, x0
        and     x15, x15, x8
        ldp     x22, x23, [sp, #336]
        mvn     x22, x22
        extr    x0, x22, x21, #61
        adcs    x9, x9, x0
        and     x15, x15, x9
        mvn     x23, x23
        extr    x0, x23, x22, #61
        adcs    x10, x10, x0
        and     x15, x15, x10
        ldr     x0, [sp, #352]
        eor     x0, x0, #0x1ff
        extr    x0, x0, x23, #61
        adc     x11, x11, x0
        lsr     x12, x11, #9
        orr     x11, x11, #0xfffffffffffffe00
        cmp     xzr, xzr
        adcs    xzr, x3, x12
        adcs    xzr, x15, xzr
        adcs    xzr, x11, xzr
        adcs    x3, x3, x12
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adc     x11, x11, xzr
        and     x11, x11, #0x1ff
        stp     x3, x4, [x27, #72]
        stp     x5, x6, [x27, #88]
        stp     x7, x8, [x27, #104]
        stp     x9, x10, [x27, #120]
        str     x11, [x27, #136]
        CFI_INC_SP(512)
        CFI_POP2(x29,x30)
        CFI_POP2(x27,x28)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_mul_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_mul_p521:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_DEC_SP(80)
        ldr     q6, [x2]
        ldp     x10, x17, [x1, #16]
        ldr     q4, [x1]
        ldr     q16, [x2, #32]
        ldp     x5, x20, [x2, #16]
        ldr     q2, [x1, #32]
        movi    v31.2D, #0x00000000ffffffff
        uzp2    v17.4S, v6.4S, v6.4S
        rev64   v7.4S, v6.4S
        ldp     x15, x21, [x1]
        xtn     v25.2S, v6.2D
        xtn     v22.2S, v4.2D
        subs    x14, x10, x17
        mul     v7.4S, v7.4S, v4.4S
        csetm   x8, cc
        rev64   v3.4S, v16.4S
        xtn     v1.2S, v16.2D
        ldp     x13, x16, [x2]
        mul     x26, x10, x5
        uzp2    v16.4S, v16.4S, v16.4S
        uaddlp  v26.2D, v7.4S
        cneg    x4, x14, cc
        subs    x24, x15, x21
        xtn     v5.2S, v2.2D
        mul     v28.4S, v3.4S, v2.4S
        shl     v26.2D, v26.2D, #32
        mul     x22, x17, x20
        umull   v20.2D, v22.2S, v25.2S
        uzp2    v6.4S, v4.4S, v4.4S
        umull   v18.2D, v22.2S, v17.2S
        uzp2    v4.4S, v2.4S, v2.4S
        cneg    x14, x24, cc
        csetm   x7, cc
        umulh   x11, x17, x20
        usra    v18.2D, v20.2D, #32
        uaddlp  v7.2D, v28.4S
        subs    x19, x16, x13
        umlal   v26.2D, v22.2S, v25.2S
        cneg    x19, x19, cc
        shl     v28.2D, v7.2D, #32
        umull   v7.2D, v5.2S, v1.2S
        umull   v30.2D, v5.2S, v16.2S
        cinv    x6, x7, cc
        mul     x25, x14, x19
        umlal   v28.2D, v5.2S, v1.2S
        umull   v21.2D, v6.2S, v17.2S
        umulh   x14, x14, x19
        usra    v30.2D, v7.2D, #32
        subs    x9, x20, x5
        and     v29.16B, v18.16B, v31.16B
        cinv    x23, x8, cc
        mov     x8, v26.d[1]
        cneg    x12, x9, cc
        usra    v21.2D, v18.2D, #32
        umlal   v29.2D, v6.2S, v25.2S
        mul     x24, x4, x12
        umull   v18.2D, v4.2S, v16.2S
        movi    v25.2D, #0x00000000ffffffff
        eor     x9, x14, x6
        and     v7.16B, v30.16B, v25.16B
        usra    v21.2D, v29.2D, #32
        umulh   x7, x10, x5
        usra    v18.2D, v30.2D, #32
        umlal   v7.2D, v4.2S, v1.2S
        mov     x19, v21.d[0]
        umulh   x3, x4, x12
        mov     x14, v21.d[1]
        usra    v18.2D, v7.2D, #32
        adds    x4, x8, x19
        mov     x8, v26.d[0]
        adcs    x19, x26, x14
        adcs    x14, x22, x7
        adc     x12, x11, xzr
        adds    x11, x4, x8
        adcs    x26, x19, x4
        adcs    x22, x14, x19
        eor     x4, x24, x23
        adcs    x14, x12, x14
        eor     x7, x25, x6
        adc     x25, xzr, x12
        eor     x19, x3, x23
        adds    x3, x26, x8
        adcs    x24, x22, x11
        adcs    x12, x14, x26
        adcs    x22, x25, x22
        adcs    x26, xzr, x14
        adc     x14, xzr, x25
        cmn     x23, #0x1
        adcs    x22, x22, x4
        adcs    x19, x26, x19
        adc     x25, x14, x23
        subs    x14, x21, x17
        cneg    x23, x14, cc
        csetm   x26, cc
        subs    x4, x20, x16
        cneg    x14, x4, cc
        cinv    x4, x26, cc
        cmn     x6, #0x1
        adcs    x11, x11, x7
        mul     x7, x23, x14
        adcs    x9, x3, x9
        adcs    x26, x24, x6
        umulh   x3, x23, x14
        adcs    x14, x12, x6
        adcs    x22, x22, x6
        adcs    x12, x19, x6
        extr    x24, x11, x8, #55
        adc     x6, x25, x6
        subs    x19, x15, x17
        csetm   x17, cc
        cneg    x23, x19, cc
        subs    x19, x20, x13
        lsl     x25, x8, #9
        eor     x8, x7, x4
        cneg    x20, x19, cc
        umulh   x7, x23, x20
        cinv    x19, x17, cc
        subs    x17, x15, x10
        csetm   x15, cc
        stp     x25, x24, [sp, #32]
        cneg    x24, x17, cc
        mul     x20, x23, x20
        subs    x25, x5, x13
        cneg    x13, x25, cc
        cinv    x15, x15, cc
        mul     x25, x24, x13
        subs    x21, x21, x10
        csetm   x23, cc
        cneg    x17, x21, cc
        subs    x21, x5, x16
        umulh   x13, x24, x13
        cinv    x10, x23, cc
        cneg    x23, x21, cc
        cmn     x4, #0x1
        adcs    x14, x14, x8
        eor     x21, x3, x4
        adcs    x21, x22, x21
        eor     x5, x20, x19
        adcs    x24, x12, x4
        mul     x12, x17, x23
        eor     x8, x25, x15
        adc     x25, x6, x4
        cmn     x15, #0x1
        adcs    x6, x9, x8
        ldp     x20, x8, [x2, #48]
        eor     x9, x13, x15
        adcs    x4, x26, x9
        umulh   x26, x17, x23
        ldp     x17, x13, [x1, #48]
        adcs    x9, x14, x15
        adcs    x16, x21, x15
        adcs    x14, x24, x15
        eor     x21, x7, x19
        mul     x23, x17, x20
        adc     x24, x25, x15
        cmn     x19, #0x1
        adcs    x7, x4, x5
        adcs    x9, x9, x21
        umulh   x3, x13, x8
        adcs    x16, x16, x19
        adcs    x22, x14, x19
        eor     x5, x12, x10
        adc     x12, x24, x19
        cmn     x10, #0x1
        adcs    x19, x7, x5
        eor     x14, x26, x10
        mov     x7, v28.d[1]
        adcs    x24, x9, x14
        extr    x4, x19, x6, #55
        umulh   x15, x17, x20
        mov     x14, v18.d[1]
        lsr     x9, x19, #55
        adcs    x5, x16, x10
        mov     x16, v18.d[0]
        adcs    x19, x22, x10
        str     x9, [sp, #64]
        extr    x25, x6, x11, #55
        adc     x21, x12, x10
        subs    x26, x17, x13
        stp     x25, x4, [sp, #48]
        stp     x19, x21, [sp, #16]
        csetm   x6, cc
        cneg    x4, x26, cc
        mul     x19, x13, x8
        subs    x11, x8, x20
        stp     x24, x5, [sp]
        ldp     x21, x10, [x1, #32]
        cinv    x12, x6, cc
        cneg    x6, x11, cc
        mov     x9, v28.d[0]
        umulh   x25, x4, x6
        adds    x22, x7, x16
        ldp     x16, x5, [x2, #32]
        adcs    x14, x23, x14
        adcs    x11, x19, x15
        adc     x24, x3, xzr
        adds    x3, x22, x9
        adcs    x15, x14, x22
        mul     x22, x4, x6
        adcs    x6, x11, x14
        adcs    x4, x24, x11
        eor     x14, x25, x12
        adc     x26, xzr, x24
        subs    x7, x21, x10
        csetm   x23, cc
        cneg    x19, x7, cc
        subs    x24, x5, x16
        cneg    x11, x24, cc
        cinv    x7, x23, cc
        adds    x25, x15, x9
        eor     x23, x22, x12
        adcs    x22, x6, x3
        mul     x24, x19, x11
        adcs    x15, x4, x15
        adcs    x6, x26, x6
        umulh   x19, x19, x11
        adcs    x11, xzr, x4
        adc     x26, xzr, x26
        cmn     x12, #0x1
        adcs    x4, x6, x23
        eor     x6, x24, x7
        adcs    x14, x11, x14
        adc     x26, x26, x12
        subs    x11, x10, x13
        cneg    x12, x11, cc
        csetm   x11, cc
        eor     x19, x19, x7
        subs    x24, x8, x5
        cinv    x11, x11, cc
        cneg    x24, x24, cc
        cmn     x7, #0x1
        adcs    x3, x3, x6
        mul     x23, x12, x24
        adcs    x25, x25, x19
        adcs    x6, x22, x7
        umulh   x19, x12, x24
        adcs    x22, x15, x7
        adcs    x12, x4, x7
        eor     x24, x23, x11
        adcs    x4, x14, x7
        adc     x26, x26, x7
        eor     x19, x19, x11
        subs    x14, x21, x17
        cneg    x7, x14, cc
        csetm   x14, cc
        subs    x23, x20, x16
        cinv    x14, x14, cc
        cneg    x23, x23, cc
        cmn     x11, #0x1
        adcs    x22, x22, x24
        mul     x24, x7, x23
        adcs    x15, x12, x19
        adcs    x4, x4, x11
        adc     x19, x26, x11
        umulh   x26, x7, x23
        subs    x7, x21, x13
        eor     x11, x24, x14
        cneg    x23, x7, cc
        csetm   x12, cc
        subs    x7, x8, x16
        cneg    x7, x7, cc
        cinv    x12, x12, cc
        cmn     x14, #0x1
        eor     x26, x26, x14
        adcs    x11, x25, x11
        mul     x25, x23, x7
        adcs    x26, x6, x26
        adcs    x6, x22, x14
        adcs    x24, x15, x14
        umulh   x23, x23, x7
        adcs    x4, x4, x14
        adc     x22, x19, x14
        eor     x14, x25, x12
        eor     x7, x23, x12
        cmn     x12, #0x1
        adcs    x14, x26, x14
        ldp     x19, x25, [x2]
        ldp     x15, x23, [x2, #16]
        adcs    x26, x6, x7
        adcs    x24, x24, x12
        adcs    x7, x4, x12
        adc     x4, x22, x12
        subs    x19, x19, x16
        ldp     x16, x22, [x1]
        sbcs    x6, x25, x5
        ldp     x12, x25, [x1, #16]
        sbcs    x15, x15, x20
        sbcs    x8, x23, x8
        csetm   x23, cc
        subs    x21, x21, x16
        eor     x16, x19, x23
        sbcs    x19, x10, x22
        eor     x22, x6, x23
        eor     x8, x8, x23
        sbcs    x6, x17, x12
        sbcs    x13, x13, x25
        csetm   x12, cc
        subs    x10, x10, x17
        cneg    x17, x10, cc
        csetm   x25, cc
        subs    x5, x20, x5
        eor     x10, x19, x12
        cneg    x19, x5, cc
        eor     x20, x15, x23
        eor     x21, x21, x12
        cinv    x15, x25, cc
        mul     x25, x17, x19
        subs    x16, x16, x23
        sbcs    x5, x22, x23
        eor     x6, x6, x12
        sbcs    x20, x20, x23
        eor     x22, x13, x12
        sbc     x8, x8, x23
        subs    x21, x21, x12
        umulh   x19, x17, x19
        sbcs    x10, x10, x12
        sbcs    x17, x6, x12
        eor     x6, x19, x15
        eor     x19, x25, x15
        umulh   x25, x17, x20
        sbc     x13, x22, x12
        cmn     x15, #0x1
        adcs    x22, x14, x19
        adcs    x19, x26, x6
        ldp     x6, x26, [sp]
        adcs    x14, x24, x15
        umulh   x24, x21, x16
        adcs    x7, x7, x15
        adc     x15, x4, x15
        adds    x4, x9, x6
        eor     x9, x23, x12
        adcs    x12, x3, x26
        stp     x4, x12, [sp]
        ldp     x4, x26, [sp, #16]
        umulh   x12, x10, x5
        ldp     x6, x23, [sp, #32]
        adcs    x3, x11, x4
        mul     x4, x13, x8
        adcs    x26, x22, x26
        ldp     x22, x11, [sp, #48]
        adcs    x6, x19, x6
        stp     x3, x26, [sp, #16]
        mul     x26, x10, x5
        adcs    x14, x14, x23
        stp     x6, x14, [sp, #32]
        ldr     x6, [sp, #64]
        adcs    x22, x7, x22
        adcs    x14, x15, x11
        mul     x11, x17, x20
        adc     x19, x6, xzr
        stp     x22, x14, [sp, #48]
        adds    x14, x26, x24
        str     x19, [sp, #64]
        umulh   x19, x13, x8
        adcs    x7, x11, x12
        adcs    x22, x4, x25
        mul     x6, x21, x16
        adc     x19, x19, xzr
        subs    x11, x17, x13
        cneg    x12, x11, cc
        csetm   x11, cc
        subs    x24, x8, x20
        cinv    x11, x11, cc
        cneg    x24, x24, cc
        adds    x4, x14, x6
        adcs    x14, x7, x14
        mul     x3, x12, x24
        adcs    x7, x22, x7
        adcs    x22, x19, x22
        umulh   x12, x12, x24
        adc     x24, xzr, x19
        adds    x19, x14, x6
        eor     x3, x3, x11
        adcs    x26, x7, x4
        adcs    x14, x22, x14
        adcs    x25, x24, x7
        adcs    x23, xzr, x22
        eor     x7, x12, x11
        adc     x12, xzr, x24
        subs    x22, x21, x10
        cneg    x24, x22, cc
        csetm   x22, cc
        subs    x15, x5, x16
        cinv    x22, x22, cc
        cneg    x15, x15, cc
        cmn     x11, #0x1
        adcs    x3, x25, x3
        mul     x25, x24, x15
        adcs    x23, x23, x7
        adc     x11, x12, x11
        subs    x7, x10, x13
        umulh   x15, x24, x15
        cneg    x12, x7, cc
        csetm   x7, cc
        eor     x24, x25, x22
        eor     x25, x15, x22
        cmn     x22, #0x1
        adcs    x24, x4, x24
        adcs    x19, x19, x25
        adcs    x15, x26, x22
        adcs    x4, x14, x22
        adcs    x26, x3, x22
        adcs    x25, x23, x22
        adc     x23, x11, x22
        subs    x14, x21, x17
        cneg    x3, x14, cc
        csetm   x11, cc
        subs    x14, x8, x5
        cneg    x14, x14, cc
        cinv    x7, x7, cc
        subs    x13, x21, x13
        cneg    x21, x13, cc
        csetm   x13, cc
        mul     x22, x12, x14
        subs    x8, x8, x16
        cinv    x13, x13, cc
        umulh   x14, x12, x14
        cneg    x12, x8, cc
        subs    x8, x20, x16
        cneg    x8, x8, cc
        cinv    x16, x11, cc
        eor     x22, x22, x7
        cmn     x7, #0x1
        eor     x14, x14, x7
        adcs    x4, x4, x22
        mul     x11, x3, x8
        adcs    x22, x26, x14
        adcs    x14, x25, x7
        eor     x25, x24, x9
        adc     x26, x23, x7
        umulh   x7, x3, x8
        subs    x17, x10, x17
        cneg    x24, x17, cc
        eor     x3, x11, x16
        csetm   x11, cc
        subs    x20, x20, x5
        cneg    x5, x20, cc
        cinv    x11, x11, cc
        cmn     x16, #0x1
        mul     x17, x21, x12
        eor     x8, x7, x16
        adcs    x10, x19, x3
        and     x19, x9, #0x1ff
        adcs    x20, x15, x8
        umulh   x15, x21, x12
        eor     x12, x10, x9
        eor     x8, x6, x9
        adcs    x6, x4, x16
        adcs    x4, x22, x16
        adcs    x21, x14, x16
        adc     x7, x26, x16
        mul     x10, x24, x5
        cmn     x13, #0x1
        ldp     x3, x14, [x1]
        eor     x17, x17, x13
        umulh   x5, x24, x5
        adcs    x20, x20, x17
        eor     x17, x15, x13
        adcs    x16, x6, x17
        eor     x22, x10, x11
        adcs    x23, x4, x13
        extr    x10, x14, x3, #52
        and     x26, x3, #0xfffffffffffff
        adcs    x24, x21, x13
        and     x15, x10, #0xfffffffffffff
        adc     x6, x7, x13
        cmn     x11, #0x1
        adcs    x17, x20, x22
        eor     x4, x5, x11
        ldp     x21, x10, [sp]
        adcs    x7, x16, x4
        eor     x16, x17, x9
        eor     x13, x7, x9
        ldp     x3, x17, [sp, #16]
        adcs    x7, x23, x11
        eor     x23, x7, x9
        ldp     x5, x22, [sp, #32]
        adcs    x7, x24, x11
        adc     x24, x6, x11
        ldr     x6, [x2, #64]
        adds    x20, x8, x21
        lsl     x11, x20, #9
        eor     x4, x7, x9
        orr     x7, x11, x19
        eor     x8, x24, x9
        adcs    x11, x25, x10
        mul     x26, x6, x26
        ldp     x19, x24, [sp, #48]
        adcs    x12, x12, x3
        adcs    x16, x16, x17
        adcs    x9, x13, x5
        ldr     x25, [sp, #64]
        extr    x20, x11, x20, #55
        adcs    x13, x23, x22
        adcs    x4, x4, x19
        extr    x23, x12, x11, #55
        adcs    x8, x8, x24
        adc     x11, x25, xzr
        adds    x21, x9, x21
        extr    x9, x16, x12, #55
        lsr     x12, x16, #55
        adcs    x10, x13, x10
        mul     x15, x6, x15
        adcs    x13, x4, x3
        ldp     x16, x4, [x2]
        ldr     x3, [x1, #64]
        adcs    x17, x8, x17
        adcs    x5, x5, x7
        adcs    x20, x22, x20
        adcs    x8, x19, x23
        and     x22, x16, #0xfffffffffffff
        ldp     x19, x7, [x1, #16]
        adcs    x9, x24, x9
        extr    x24, x4, x16, #52
        adc     x16, x12, x25
        mul     x22, x3, x22
        and     x25, x24, #0xfffffffffffff
        extr    x14, x19, x14, #40
        and     x12, x14, #0xfffffffffffff
        extr    x23, x7, x19, #28
        ldp     x19, x24, [x2, #16]
        mul     x14, x3, x25
        and     x23, x23, #0xfffffffffffff
        add     x22, x26, x22
        lsl     x11, x11, #48
        lsr     x26, x22, #52
        lsl     x25, x22, #12
        mul     x22, x6, x12
        extr    x12, x19, x4, #40
        add     x4, x15, x14
        mul     x15, x6, x23
        add     x4, x4, x26
        extr    x23, x24, x19, #28
        ldp     x14, x19, [x1, #32]
        and     x26, x12, #0xfffffffffffff
        extr    x12, x4, x25, #12
        and     x25, x23, #0xfffffffffffff
        adds    x21, x21, x12
        mul     x12, x3, x26
        extr    x23, x14, x7, #16
        and     x23, x23, #0xfffffffffffff
        mul     x7, x3, x25
        ldp     x25, x26, [x2, #32]
        add     x12, x22, x12
        extr    x22, x19, x14, #56
        mul     x23, x6, x23
        lsr     x14, x14, #4
        extr    x24, x25, x24, #16
        add     x7, x15, x7
        and     x15, x24, #0xfffffffffffff
        and     x22, x22, #0xfffffffffffff
        lsr     x24, x4, #52
        mul     x15, x3, x15
        and     x14, x14, #0xfffffffffffff
        add     x12, x12, x24
        lsl     x24, x4, #12
        lsr     x4, x12, #52
        extr    x24, x12, x24, #24
        adcs    x10, x10, x24
        lsl     x24, x12, #12
        add     x12, x7, x4
        mul     x22, x6, x22
        add     x4, x23, x15
        extr    x7, x12, x24, #36
        adcs    x13, x13, x7
        lsl     x15, x12, #12
        add     x7, x4, x11
        lsr     x24, x12, #52
        ldp     x23, x11, [x2, #48]
        add     x4, x7, x24
        mul     x12, x6, x14
        extr    x7, x26, x25, #56
        extr    x14, x4, x15, #48
        and     x2, x7, #0xfffffffffffff
        extr    x24, x11, x23, #32
        ldp     x15, x7, [x1, #48]
        and     x1, x24, #0xfffffffffffff
        lsr     x24, x4, #52
        mul     x2, x3, x2
        extr    x26, x23, x26, #44
        lsr     x23, x25, #4
        and     x23, x23, #0xfffffffffffff
        and     x25, x26, #0xfffffffffffff
        extr    x26, x7, x15, #32
        extr    x19, x15, x19, #44
        mul     x23, x3, x23
        and     x15, x26, #0xfffffffffffff
        lsl     x26, x4, #12
        and     x4, x19, #0xfffffffffffff
        lsr     x11, x11, #20
        mul     x19, x6, x4
        adcs    x17, x17, x14
        add     x14, x22, x2
        add     x22, x12, x23
        lsr     x7, x7, #20
        add     x22, x22, x24
        extr    x2, x22, x26, #60
        mul     x24, x3, x25
        lsr     x22, x22, #52
        add     x14, x14, x22
        lsl     x22, x2, #8
        extr    x22, x14, x22, #8
        lsl     x2, x14, #12
        mul     x1, x3, x1
        adcs    x12, x5, x22
        mul     x5, x6, x15
        and     x26, x10, x13
        and     x4, x26, x17
        add     x23, x19, x24
        lsr     x14, x14, #52
        mul     x22, x3, x11
        add     x11, x23, x14
        extr    x25, x11, x2, #20
        lsl     x19, x11, #12
        adcs    x25, x20, x25
        and     x14, x4, x12
        add     x1, x5, x1
        and     x14, x14, x25
        mul     x15, x6, x7
        add     x26, x15, x22
        mul     x6, x6, x3
        lsr     x22, x11, #52
        add     x4, x1, x22
        lsr     x1, x4, #52
        extr    x3, x4, x19, #32
        lsl     x15, x4, #12
        add     x7, x26, x1
        adcs    x23, x8, x3
        extr    x20, x7, x15, #44
        and     x3, x14, x23
        lsr     x19, x7, #44
        adcs    x7, x9, x20
        add     x11, x6, x19
        adc     x4, x16, x11
        lsr     x14, x4, #9
        cmp     xzr, xzr
        and     x15, x3, x7
        orr     x3, x4, #0xfffffffffffffe00
        adcs    xzr, x21, x14
        adcs    xzr, x15, xzr
        adcs    xzr, x3, xzr
        adcs    x11, x21, x14
        and     x14, x11, #0x1ff
        adcs    x1, x10, xzr
        extr    x10, x1, x11, #9
        str     x14, [x0, #64]
        adcs    x14, x13, xzr
        extr    x11, x14, x1, #9
        adcs    x1, x17, xzr
        extr    x4, x1, x14, #9
        stp     x10, x11, [x0]
        adcs    x11, x12, xzr
        extr    x14, x11, x1, #9
        adcs    x10, x25, xzr
        extr    x11, x10, x11, #9
        stp     x4, x14, [x0, #16]
        adcs    x14, x23, xzr
        extr    x10, x14, x10, #9
        adcs    x1, x7, xzr
        stp     x11, x10, [x0, #32]
        extr    x14, x1, x14, #9
        adc     x10, x3, xzr
        extr    x26, x10, x1, #9
        stp     x14, x26, [x0, #48]
        CFI_INC_SP(80)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_mul_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_sqr_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_sqr_p521:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        ldr     q23, [x1, #32]
        ldp     x9, x2, [x1, #32]
        ldr     q16, [x1, #32]
        ldr     q20, [x1, #48]
        ldp     x6, x13, [x1, #48]
        rev64   v2.4S, v23.4S
        mul     x14, x9, x2
        ldr     q31, [x1, #48]
        subs    x22, x9, x2
        uzp2    v26.4S, v23.4S, v23.4S
        mul     v30.4S, v2.4S, v16.4S
        xtn     v0.2S, v20.2D
        csetm   x12, cc
        xtn     v21.2S, v16.2D
        xtn     v23.2S, v23.2D
        umulh   x10, x9, x6
        rev64   v27.4S, v31.4S
        umull   v2.2D, v21.2S, v26.2S
        cneg    x23, x22, cc
        uaddlp  v25.2D, v30.4S
        umull   v18.2D, v21.2S, v23.2S
        mul     x22, x9, x6
        mul     v6.4S, v27.4S, v20.4S
        uzp2    v17.4S, v20.4S, v20.4S
        shl     v20.2D, v25.2D, #32
        uzp2    v27.4S, v31.4S, v31.4S
        mul     x16, x2, x13
        umlal   v20.2D, v21.2S, v23.2S
        usra    v2.2D, v18.2D, #32
        adds    x8, x22, x10
        umull   v25.2D, v17.2S, v27.2S
        xtn     v31.2S, v31.2D
        movi    v1.2D, #0xffffffff
        adc     x3, x10, xzr
        umulh   x21, x2, x13
        uzp2    v21.4S, v16.4S, v16.4S
        umull   v18.2D, v0.2S, v27.2S
        subs    x19, x13, x6
        and     v7.16B, v2.16B, v1.16B
        umull   v27.2D, v0.2S, v31.2S
        cneg    x20, x19, cc
        movi    v30.2D, #0xffffffff
        umull   v16.2D, v21.2S, v26.2S
        umlal   v7.2D, v21.2S, v23.2S
        mul     x19, x23, x20
        cinv    x7, x12, cc
        uaddlp  v6.2D, v6.4S
        eor     x12, x19, x7
        adds    x11, x8, x16
        umulh   x10, x23, x20
        ldr     q1, [x1]
        usra    v16.2D, v2.2D, #32
        adcs    x19, x3, x21
        shl     v2.2D, v6.2D, #32
        adc     x20, x21, xzr
        adds    x17, x19, x16
        usra    v18.2D, v27.2D, #32
        adc     x19, x20, xzr
        cmn     x7, #0x1
        umlal   v2.2D, v0.2S, v31.2S
        umulh   x16, x9, x2
        adcs    x8, x11, x12
        usra    v16.2D, v7.2D, #32
        ldr     x12, [x1, #64]
        eor     x20, x10, x7
        umulh   x10, x6, x13
        mov     x23, v2.d[0]
        mov     x3, v2.d[1]
        adcs    x21, x17, x20
        usra    v25.2D, v18.2D, #32
        and     v23.16B, v18.16B, v30.16B
        adc     x7, x19, x7
        adds    x22, x22, x22
        ldr     q7, [x1, #16]
        adcs    x17, x8, x8
        umlal   v23.2D, v17.2S, v31.2S
        mov     x19, v16.d[0]
        mul     x11, x12, x12
        ldr     q4, [x1]
        usra    v25.2D, v23.2D, #32
        add     x5, x12, x12
        adcs    x15, x21, x21
        ldr     q28, [x1]
        mov     x12, v20.d[1]
        adcs    x24, x7, x7
        mov     x21, v16.d[1]
        adc     x4, xzr, xzr
        adds    x19, x19, x14
        ldr     q18, [x1, #16]
        xtn     v26.2S, v1.2D
        adcs    x8, x12, x16
        adc     x21, x21, xzr
        adds    x7, x19, x14
        xtn     v23.2S, v7.2D
        rev64   v21.4S, v28.4S
        adcs    x12, x8, x16
        ldp     x20, x19, [x1]
        mov     x16, v25.d[1]
        xtn     v22.2S, v28.2D
        adc     x14, x21, xzr
        adds    x8, x22, x12
        uzp2    v24.4S, v28.4S, v28.4S
        rev64   v28.4S, v18.4S
        mul     x12, x6, x13
        mul     v16.4S, v21.4S, v1.4S
        shrn    v31.2S, v7.2D, #32
        adcs    x22, x17, x14
        mov     x14, v25.d[0]
        and     x21, x20, #0xfffffffffffff
        umull   v17.2D, v26.2S, v24.2S
        ldr     q2, [x1, #32]
        adcs    x17, x15, xzr
        ldr     q30, [x1, #48]
        umull   v7.2D, v26.2S, v22.2S
        adcs    x15, x24, xzr
        ldr     q0, [x1, #16]
        movi    v6.2D, #0xffffffff
        adc     x4, x4, xzr
        adds    x14, x14, x12
        uzp1    v27.4S, v18.4S, v4.4S
        uzp2    v19.4S, v1.4S, v1.4S
        adcs    x24, x3, x10
        mul     x3, x5, x21
        umull   v29.2D, v23.2S, v31.2S
        ldr     q5, [x1]
        adc     x21, x16, xzr
        adds    x16, x14, x12
        extr    x12, x19, x20, #52
        umull   v18.2D, v19.2S, v24.2S
        adcs    x24, x24, x10
        and     x10, x12, #0xfffffffffffff
        ldp     x14, x12, [x1, #16]
        usra    v17.2D, v7.2D, #32
        adc     x21, x21, xzr
        adds    x23, x23, x17
        mul     x17, x5, x10
        shl     v21.2D, v29.2D, #33
        lsl     x10, x3, #12
        lsr     x1, x3, #52
        rev64   v29.4S, v2.4S
        uaddlp  v25.2D, v16.4S
        add     x17, x17, x1
        adcs    x16, x16, x15
        extr    x3, x14, x19, #40
        mov     x15, v20.d[0]
        extr    x10, x17, x10, #12
        and     x3, x3, #0xfffffffffffff
        shl     v3.2D, v25.2D, #32
        and     v6.16B, v17.16B, v6.16B
        mul     x1, x5, x3
        usra    v18.2D, v17.2D, #32
        adcs    x3, x24, x4
        extr    x4, x12, x14, #28
        umlal   v6.2D, v19.2S, v22.2S
        xtn     v20.2S, v2.2D
        umlal   v3.2D, v26.2S, v22.2S
        movi    v26.2D, #0xffffffff
        lsr     x24, x17, #52
        and     x4, x4, #0xfffffffffffff
        uzp2    v19.4S, v2.4S, v2.4S
        add     x1, x1, x24
        mul     x24, x5, x4
        lsl     x4, x17, #12
        xtn     v24.2S, v5.2D
        extr    x17, x1, x4, #24
        adc     x21, x21, xzr
        umlal   v21.2D, v23.2S, v23.2S
        adds    x4, x15, x10
        lsl     x10, x1, #12
        adcs    x15, x7, x17
        mul     v23.4S, v28.4S, v4.4S
        and     x7, x4, #0x1ff
        lsr     x17, x1, #52
        umulh   x1, x19, x12
        uzp2    v17.4S, v5.4S, v5.4S
        extr    x4, x15, x4, #9
        add     x24, x24, x17
        mul     v29.4S, v29.4S, v5.4S
        extr    x17, x24, x10, #36
        extr    x10, x9, x12, #16
        uzp1    v28.4S, v4.4S, v4.4S
        adcs    x17, x8, x17
        and     x8, x10, #0xfffffffffffff
        umull   v16.2D, v24.2S, v20.2S
        extr    x10, x17, x15, #9
        mul     x15, x5, x8
        stp     x4, x10, [x0]
        lsl     x4, x24, #12
        lsr     x8, x9, #4
        uaddlp  v4.2D, v23.4S
        and     x8, x8, #0xfffffffffffff
        umull   v23.2D, v24.2S, v19.2S
        mul     x8, x5, x8
        extr    x10, x2, x9, #56
        lsr     x24, x24, #52
        and     x10, x10, #0xfffffffffffff
        add     x15, x15, x24
        extr    x4, x15, x4, #48
        mul     x24, x5, x10
        lsr     x10, x15, #52
        usra    v23.2D, v16.2D, #32
        add     x10, x8, x10
        shl     v4.2D, v4.2D, #32
        adcs    x22, x22, x4
        extr    x4, x6, x2, #44
        lsl     x15, x15, #12
        lsr     x8, x10, #52
        extr    x15, x10, x15, #60
        and     x10, x4, #0xfffffffffffff
        umlal   v4.2D, v28.2S, v27.2S
        add     x8, x24, x8
        extr    x4, x13, x6, #32
        mul     x24, x5, x10
        uzp2    v16.4S, v30.4S, v30.4S
        lsl     x10, x15, #8
        rev64   v28.4S, v30.4S
        and     x15, x4, #0xfffffffffffff
        extr    x4, x8, x10, #8
        mul     x10, x5, x15
        lsl     x15, x8, #12
        adcs    x23, x23, x4
        lsr     x4, x8, #52
        lsr     x8, x13, #20
        add     x4, x24, x4
        mul     x8, x5, x8
        lsr     x24, x4, #52
        extr    x15, x4, x15, #20
        lsl     x4, x4, #12
        add     x10, x10, x24
        adcs    x15, x16, x15
        extr    x4, x10, x4, #32
        umulh   x5, x20, x14
        adcs    x3, x3, x4
        usra    v18.2D, v6.2D, #32
        lsl     x16, x10, #12
        extr    x24, x15, x23, #9
        lsr     x10, x10, #52
        uzp2    v27.4S, v0.4S, v0.4S
        add     x8, x8, x10
        extr    x10, x3, x15, #9
        extr    x4, x22, x17, #9
        and     v25.16B, v23.16B, v26.16B
        lsr     x17, x8, #44
        extr    x15, x8, x16, #44
        extr    x16, x23, x22, #9
        xtn     v7.2S, v30.2D
        mov     x8, v4.d[0]
        stp     x24, x10, [x0, #32]
        uaddlp  v30.2D, v29.4S
        stp     x4, x16, [x0, #16]
        umulh   x24, x20, x19
        adcs    x15, x21, x15
        adc     x16, x11, x17
        subs    x11, x20, x19
        xtn     v5.2S, v0.2D
        csetm   x17, cc
        extr    x3, x15, x3, #9
        mov     x22, v4.d[1]
        cneg    x21, x11, cc
        subs    x10, x12, x14
        mul     v31.4S, v28.4S, v0.4S
        cneg    x10, x10, cc
        cinv    x11, x17, cc
        shl     v4.2D, v30.2D, #32
        umull   v28.2D, v5.2S, v16.2S
        extr    x23, x16, x15, #9
        adds    x4, x8, x5
        mul     x17, x21, x10
        umull   v22.2D, v5.2S, v7.2S
        adc     x15, x5, xzr
        adds    x4, x4, x22
        uaddlp  v2.2D, v31.4S
        lsr     x5, x16, #9
        adcs    x16, x15, x1
        mov     x15, v18.d[0]
        adc     x1, x1, xzr
        umulh   x10, x21, x10
        adds    x22, x16, x22
        umlal   v4.2D, v24.2S, v20.2S
        umull   v30.2D, v27.2S, v16.2S
        stp     x3, x23, [x0, #48]
        add     x3, x7, x5
        adc     x16, x1, xzr
        usra    v28.2D, v22.2D, #32
        mul     x23, x20, x19
        eor     x1, x17, x11
        cmn     x11, #0x1
        mov     x17, v18.d[1]
        umull   v18.2D, v17.2S, v19.2S
        adcs    x7, x4, x1
        eor     x1, x10, x11
        umlal   v25.2D, v17.2S, v20.2S
        movi    v16.2D, #0xffffffff
        adcs    x22, x22, x1
        usra    v18.2D, v23.2D, #32
        umulh   x4, x14, x14
        adc     x1, x16, x11
        adds    x10, x8, x8
        shl     v23.2D, v2.2D, #32
        str     x3, [x0, #64]
        adcs    x5, x7, x7
        and     v16.16B, v28.16B, v16.16B
        usra    v30.2D, v28.2D, #32
        adcs    x7, x22, x22
        mov     x21, v3.d[1]
        adcs    x11, x1, x1
        umlal   v16.2D, v27.2S, v7.2S
        adc     x22, xzr, xzr
        adds    x16, x15, x23
        mul     x8, x14, x12
        umlal   v23.2D, v5.2S, v7.2S
        usra    v18.2D, v25.2D, #32
        umulh   x15, x14, x12
        adcs    x21, x21, x24
        usra    v30.2D, v16.2D, #32
        adc     x1, x17, xzr
        adds    x3, x16, x23
        adcs    x21, x21, x24
        adc     x1, x1, xzr
        adds    x24, x10, x21
        umulh   x21, x12, x12
        adcs    x16, x5, x1
        adcs    x10, x7, xzr
        mov     x17, v21.d[1]
        adcs    x23, x11, xzr
        adc     x5, x22, xzr
        adds    x1, x4, x8
        adcs    x22, x17, x15
        ldp     x17, x4, [x0]
        mov     x11, v21.d[0]
        adc     x21, x21, xzr
        adds    x1, x1, x8
        adcs    x15, x22, x15
        adc     x8, x21, xzr
        adds    x22, x11, x10
        mov     x21, v3.d[0]
        adcs    x11, x1, x23
        ldp     x1, x10, [x0, #16]
        adcs    x15, x15, x5
        adc     x7, x8, xzr
        adds    x8, x17, x21
        mov     x23, v4.d[1]
        ldp     x5, x21, [x0, #32]
        adcs    x17, x4, x3
        ldr     x4, [x0, #64]
        mov     x3, v18.d[0]
        adcs    x24, x1, x24
        stp     x8, x17, [x0]
        adcs    x17, x10, x16
        ldp     x1, x16, [x0, #48]
        adcs    x5, x5, x22
        adcs    x8, x21, x11
        stp     x5, x8, [x0, #32]
        adcs    x1, x1, x15
        mov     x15, v23.d[1]
        adcs    x21, x16, x7
        stp     x1, x21, [x0, #48]
        adc     x10, x4, xzr
        subs    x7, x14, x12
        mov     x16, v18.d[1]
        cneg    x5, x7, cc
        csetm   x4, cc
        subs    x11, x13, x6
        mov     x8, v23.d[0]
        cneg    x7, x11, cc
        cinv    x21, x4, cc
        mov     x11, v30.d[0]
        adds    x4, x23, x3
        mul     x22, x5, x7
        mov     x23, v30.d[1]
        adcs    x8, x8, x16
        adcs    x16, x15, x11
        adc     x11, x23, xzr
        umulh   x3, x5, x7
        stp     x24, x17, [x0, #16]
        mov     x5, v4.d[0]
        subs    x15, x20, x19
        cneg    x7, x15, cc
        str     x10, [x0, #64]
        csetm   x1, cc
        subs    x24, x2, x9
        cneg    x17, x24, cc
        cinv    x15, x1, cc
        adds    x23, x4, x5
        umulh   x1, x7, x17
        adcs    x24, x8, x4
        adcs    x10, x16, x8
        eor     x8, x22, x21
        adcs    x16, x11, x16
        mul     x22, x7, x17
        eor     x17, x1, x15
        adc     x1, xzr, x11
        adds    x11, x24, x5
        eor     x7, x3, x21
        adcs    x3, x10, x23
        adcs    x24, x16, x24
        adcs    x4, x1, x10
        eor     x10, x22, x15
        adcs    x16, xzr, x16
        adc     x1, xzr, x1
        cmn     x21, #0x1
        adcs    x8, x4, x8
        adcs    x22, x16, x7
        adc     x7, x1, x21
        subs    x21, x19, x12
        csetm   x4, cc
        cneg    x1, x21, cc
        subs    x21, x13, x2
        cinv    x16, x4, cc
        cneg    x4, x21, cc
        cmn     x15, #0x1
        adcs    x21, x23, x10
        mul     x23, x1, x4
        adcs    x11, x11, x17
        adcs    x3, x3, x15
        umulh   x1, x1, x4
        adcs    x24, x24, x15
        adcs    x8, x8, x15
        adcs    x22, x22, x15
        eor     x17, x23, x16
        adc     x15, x7, x15
        subs    x7, x20, x14
        cneg    x7, x7, cc
        csetm   x4, cc
        subs    x10, x20, x12
        cneg    x23, x10, cc
        csetm   x10, cc
        subs    x12, x6, x9
        cinv    x20, x4, cc
        cneg    x12, x12, cc
        cmn     x16, #0x1
        eor     x1, x1, x16
        adcs    x17, x24, x17
        mul     x4, x7, x12
        adcs    x8, x8, x1
        umulh   x1, x7, x12
        adcs    x24, x22, x16
        adc     x7, x15, x16
        subs    x12, x13, x9
        cneg    x12, x12, cc
        cinv    x13, x10, cc
        subs    x19, x19, x14
        mul     x9, x23, x12
        cneg    x19, x19, cc
        csetm   x10, cc
        eor     x16, x1, x20
        subs    x22, x6, x2
        umulh   x12, x23, x12
        eor     x1, x4, x20
        cinv    x4, x10, cc
        cneg    x22, x22, cc
        cmn     x20, #0x1
        adcs    x15, x11, x1
        eor     x6, x12, x13
        adcs    x10, x3, x16
        adcs    x17, x17, x20
        eor     x23, x9, x13
        adcs    x2, x8, x20
        mul     x11, x19, x22
        adcs    x24, x24, x20
        adc     x7, x7, x20
        cmn     x13, #0x1
        adcs    x3, x10, x23
        umulh   x22, x19, x22
        adcs    x17, x17, x6
        eor     x12, x22, x4
        extr    x22, x15, x21, #63
        adcs    x8, x2, x13
        extr    x21, x21, x5, #63
        ldp     x16, x23, [x0]
        adcs    x20, x24, x13
        eor     x1, x11, x4
        adc     x6, x7, x13
        cmn     x4, #0x1
        ldp     x2, x7, [x0, #16]
        adcs    x1, x3, x1
        extr    x19, x1, x15, #63
        adcs    x14, x17, x12
        extr    x1, x14, x1, #63
        lsl     x17, x5, #1
        adcs    x8, x8, x4
        extr    x12, x8, x14, #8
        ldp     x15, x11, [x0, #32]
        adcs    x9, x20, x4
        adc     x3, x6, x4
        adds    x16, x12, x16
        extr    x6, x9, x8, #8
        ldp     x14, x12, [x0, #48]
        extr    x8, x3, x9, #8
        adcs    x20, x6, x23
        ldr     x24, [x0, #64]
        lsr     x6, x3, #8
        adcs    x8, x8, x2
        and     x2, x1, #0x1ff
        and     x1, x20, x8
        adcs    x4, x6, x7
        adcs    x3, x17, x15
        and     x1, x1, x4
        adcs    x9, x21, x11
        and     x1, x1, x3
        adcs    x6, x22, x14
        and     x1, x1, x9
        and     x21, x1, x6
        adcs    x14, x19, x12
        adc     x1, x24, x2
        cmp     xzr, xzr
        orr     x12, x1, #0xfffffffffffffe00
        lsr     x1, x1, #9
        adcs    xzr, x16, x1
        and     x21, x21, x14
        adcs    xzr, x21, xzr
        adcs    xzr, x12, xzr
        adcs    x21, x16, x1
        adcs    x1, x20, xzr
        adcs    x19, x8, xzr
        stp     x21, x1, [x0]
        adcs    x1, x4, xzr
        adcs    x21, x3, xzr
        stp     x19, x1, [x0, #16]
        adcs    x1, x9, xzr
        stp     x21, x1, [x0, #32]
        adcs    x21, x6, xzr
        adcs    x1, x14, xzr
        stp     x21, x1, [x0, #48]
        adc     x1, x12, xzr
        and     x1, x1, #0x1ff
        str     x1, [x0, #64]
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jdouble_local_sqr_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_PUSH2(x27,x28)
        CFI_PUSH2(x29,x30)
        CFI_DEC_SP(576)
        mov     x26, x0
        mov     x27, x1
        mov     x28, x2
        add     x0, sp, #0
        add     x1, x27, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sqr_p521)
        add     x0, sp, #360
        add     x1, x28, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sqr_p521)
        add     x0, sp, #504
        add     x1, x28, #144
        add     x2, x27, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #72
        add     x1, x27, #144
        add     x2, x28, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #144
        add     x1, sp, #0
        add     x2, x28, #0
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #288
        add     x1, sp, #360
        add     x2, x27, #0
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #72
        add     x1, sp, #0
        add     x2, sp, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #504
        add     x1, sp, #360
        add     x2, sp, #504
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #360
        add     x1, sp, #144
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)
        add     x0, sp, #72
        add     x1, sp, #72
        add     x2, sp, #504
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)
        add     x0, sp, #216
        add     x1, sp, #360
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sqr_p521)
        add     x0, sp, #0
        add     x1, sp, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sqr_p521)
        add     x0, sp, #288
        add     x1, sp, #216
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #144
        add     x1, sp, #216
        add     x2, sp, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #0
        add     x1, sp, #0
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)
        add     x0, sp, #216
        add     x1, sp, #144
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)
        add     x0, sp, #360
        add     x1, sp, #360
        add     x2, x27, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #0
        add     x1, sp, #0
        add     x2, sp, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)
        add     x0, sp, #288
        add     x1, sp, #288
        add     x2, sp, #0
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)
        add     x0, sp, #216
        add     x1, sp, #216
        add     x2, sp, #504
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #360
        add     x1, sp, #360
        add     x2, x28, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #288
        add     x1, sp, #72
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)
        add     x0, sp, #288
        add     x1, sp, #288
        add     x2, sp, #216
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)
        ldp     x0, x1, [x27, #144]
        ldp     x2, x3, [x27, #160]
        ldp     x4, x5, [x27, #176]
        ldp     x6, x7, [x27, #192]
        ldr     x8, [x27, #208]
        orr     x20, x0, x1
        orr     x21, x2, x3
        orr     x22, x4, x5
        orr     x23, x6, x7
        orr     x20, x20, x21
        orr     x22, x22, x23
        orr     x20, x20, x8
        orr     x20, x20, x22
        cmp     x20, xzr
        cset    x20, ne
        ldp     x10, x11, [x28, #144]
        ldp     x12, x13, [x28, #160]
        ldp     x14, x15, [x28, #176]
        ldp     x16, x17, [x28, #192]
        ldr     x19, [x28, #208]
        orr     x21, x10, x11
        orr     x22, x12, x13
        orr     x23, x14, x15
        orr     x24, x16, x17
        orr     x21, x21, x22
        orr     x23, x23, x24
        orr     x21, x21, x19
        orr     x21, x21, x23
        csel    x0, x0, x10, ne
        csel    x1, x1, x11, ne
        csel    x2, x2, x12, ne
        csel    x3, x3, x13, ne
        csel    x4, x4, x14, ne
        csel    x5, x5, x15, ne
        csel    x6, x6, x16, ne
        csel    x7, x7, x17, ne
        csel    x8, x8, x19, ne
        cmp     x21, xzr
        cset    x21, ne
        cmp     x21, x20
        ldp     x10, x11, [sp, #360]
        ldp     x12, x13, [sp, #376]
        ldp     x14, x15, [sp, #392]
        ldp     x16, x17, [sp, #408]
        ldr     x19, [sp, #424]
        csel    x0, x0, x10, ne
        csel    x1, x1, x11, ne
        csel    x2, x2, x12, ne
        csel    x3, x3, x13, ne
        csel    x4, x4, x14, ne
        csel    x5, x5, x15, ne
        csel    x6, x6, x16, ne
        csel    x7, x7, x17, ne
        csel    x8, x8, x19, ne
        stp     x0, x1, [sp, #360]
        stp     x2, x3, [sp, #376]
        stp     x4, x5, [sp, #392]
        stp     x6, x7, [sp, #408]
        str     x8, [sp, #424]
        ldp     x20, x21, [x27, #0]
        ldp     x0, x1, [sp, #0]
        csel    x0, x20, x0, lo
        csel    x1, x21, x1, lo
        ldp     x20, x21, [x28, #0]
        csel    x0, x20, x0, hi
        csel    x1, x21, x1, hi
        ldp     x20, x21, [x27, #16]
        ldp     x2, x3, [sp, #16]
        csel    x2, x20, x2, lo
        csel    x3, x21, x3, lo
        ldp     x20, x21, [x28, #16]
        csel    x2, x20, x2, hi
        csel    x3, x21, x3, hi
        ldp     x20, x21, [x27, #32]
        ldp     x4, x5, [sp, #32]
        csel    x4, x20, x4, lo
        csel    x5, x21, x5, lo
        ldp     x20, x21, [x28, #32]
        csel    x4, x20, x4, hi
        csel    x5, x21, x5, hi
        ldp     x20, x21, [x27, #48]
        ldp     x6, x7, [sp, #48]
        csel    x6, x20, x6, lo
        csel    x7, x21, x7, lo
        ldp     x20, x21, [x28, #48]
        csel    x6, x20, x6, hi
        csel    x7, x21, x7, hi
        ldr     x20, [x27, #64]
        ldr     x8, [sp, #64]
        csel    x8, x20, x8, lo
        ldr     x21, [x28, #64]
        csel    x8, x21, x8, hi
        ldp     x20, x21, [x27, #72]
        ldp     x10, x11, [sp, #288]
        csel    x10, x20, x10, lo
        csel    x11, x21, x11, lo
        ldp     x20, x21, [x28, #72]
        csel    x10, x20, x10, hi
        csel    x11, x21, x11, hi
        ldp     x20, x21, [x27, #88]
        ldp     x12, x13, [sp, #304]
        csel    x12, x20, x12, lo
        csel    x13, x21, x13, lo
        ldp     x20, x21, [x28, #88]
        csel    x12, x20, x12, hi
        csel    x13, x21, x13, hi
        ldp     x20, x21, [x27, #104]
        ldp     x14, x15, [sp, #320]
        csel    x14, x20, x14, lo
        csel    x15, x21, x15, lo
        ldp     x20, x21, [x28, #104]
        csel    x14, x20, x14, hi
        csel    x15, x21, x15, hi
        ldp     x20, x21, [x27, #120]
        ldp     x16, x17, [sp, #336]
        csel    x16, x20, x16, lo
        csel    x17, x21, x17, lo
        ldp     x20, x21, [x28, #120]
        csel    x16, x20, x16, hi
        csel    x17, x21, x17, hi
        ldr     x20, [x27, #136]
        ldr     x19, [sp, #352]
        csel    x19, x20, x19, lo
        ldr     x21, [x28, #136]
        csel    x19, x21, x19, hi
        stp     x0, x1, [x26, #0]
        stp     x2, x3, [x26, #16]
        stp     x4, x5, [x26, #32]
        stp     x6, x7, [x26, #48]
        str     x8, [x26, #64]
        ldp     x0, x1, [sp, #360]
        ldp     x2, x3, [sp, #376]
        ldp     x4, x5, [sp, #392]
        ldp     x6, x7, [sp, #408]
        ldr     x8, [sp, #424]
        stp     x10, x11, [x26, #72]
        stp     x12, x13, [x26, #88]
        stp     x14, x15, [x26, #104]
        stp     x16, x17, [x26, #120]
        str     x19, [x26, #136]
        stp     x0, x1, [x26, #144]
        stp     x2, x3, [x26, #160]
        stp     x4, x5, [x26, #176]
        stp     x6, x7, [x26, #192]
        str     x8, [x26, #208]
        CFI_INC_SP(576)
        CFI_POP2(x29,x30)
        CFI_POP2(x27,x28)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_DEC_SP(80)
        ldr     q6, [x2]
        ldp     x10, x17, [x1, #16]
        ldr     q4, [x1]
        ldr     q16, [x2, #32]
        ldp     x5, x20, [x2, #16]
        ldr     q2, [x1, #32]
        movi    v31.2D, #0x00000000ffffffff
        uzp2    v17.4S, v6.4S, v6.4S
        rev64   v7.4S, v6.4S
        ldp     x15, x21, [x1]
        xtn     v25.2S, v6.2D
        xtn     v22.2S, v4.2D
        subs    x14, x10, x17
        mul     v7.4S, v7.4S, v4.4S
        csetm   x8, cc
        rev64   v3.4S, v16.4S
        xtn     v1.2S, v16.2D
        ldp     x13, x16, [x2]
        mul     x26, x10, x5
        uzp2    v16.4S, v16.4S, v16.4S
        uaddlp  v26.2D, v7.4S
        cneg    x4, x14, cc
        subs    x24, x15, x21
        xtn     v5.2S, v2.2D
        mul     v28.4S, v3.4S, v2.4S
        shl     v26.2D, v26.2D, #32
        mul     x22, x17, x20
        umull   v20.2D, v22.2S, v25.2S
        uzp2    v6.4S, v4.4S, v4.4S
        umull   v18.2D, v22.2S, v17.2S
        uzp2    v4.4S, v2.4S, v2.4S
        cneg    x14, x24, cc
        csetm   x7, cc
        umulh   x11, x17, x20
        usra    v18.2D, v20.2D, #32
        uaddlp  v7.2D, v28.4S
        subs    x19, x16, x13
        umlal   v26.2D, v22.2S, v25.2S
        cneg    x19, x19, cc
        shl     v28.2D, v7.2D, #32
        umull   v7.2D, v5.2S, v1.2S
        umull   v30.2D, v5.2S, v16.2S
        cinv    x6, x7, cc
        mul     x25, x14, x19
        umlal   v28.2D, v5.2S, v1.2S
        umull   v21.2D, v6.2S, v17.2S
        umulh   x14, x14, x19
        usra    v30.2D, v7.2D, #32
        subs    x9, x20, x5
        and     v29.16B, v18.16B, v31.16B
        cinv    x23, x8, cc
        mov     x8, v26.d[1]
        cneg    x12, x9, cc
        usra    v21.2D, v18.2D, #32
        umlal   v29.2D, v6.2S, v25.2S
        mul     x24, x4, x12
        umull   v18.2D, v4.2S, v16.2S
        movi    v25.2D, #0x00000000ffffffff
        eor     x9, x14, x6
        and     v7.16B, v30.16B, v25.16B
        usra    v21.2D, v29.2D, #32
        umulh   x7, x10, x5
        usra    v18.2D, v30.2D, #32
        umlal   v7.2D, v4.2S, v1.2S
        mov     x19, v21.d[0]
        umulh   x3, x4, x12
        mov     x14, v21.d[1]
        usra    v18.2D, v7.2D, #32
        adds    x4, x8, x19
        mov     x8, v26.d[0]
        adcs    x19, x26, x14
        adcs    x14, x22, x7
        adc     x12, x11, xzr
        adds    x11, x4, x8
        adcs    x26, x19, x4
        adcs    x22, x14, x19
        eor     x4, x24, x23
        adcs    x14, x12, x14
        eor     x7, x25, x6
        adc     x25, xzr, x12
        eor     x19, x3, x23
        adds    x3, x26, x8
        adcs    x24, x22, x11
        adcs    x12, x14, x26
        adcs    x22, x25, x22
        adcs    x26, xzr, x14
        adc     x14, xzr, x25
        cmn     x23, #0x1
        adcs    x22, x22, x4
        adcs    x19, x26, x19
        adc     x25, x14, x23
        subs    x14, x21, x17
        cneg    x23, x14, cc
        csetm   x26, cc
        subs    x4, x20, x16
        cneg    x14, x4, cc
        cinv    x4, x26, cc
        cmn     x6, #0x1
        adcs    x11, x11, x7
        mul     x7, x23, x14
        adcs    x9, x3, x9
        adcs    x26, x24, x6
        umulh   x3, x23, x14
        adcs    x14, x12, x6
        adcs    x22, x22, x6
        adcs    x12, x19, x6
        extr    x24, x11, x8, #55
        adc     x6, x25, x6
        subs    x19, x15, x17
        csetm   x17, cc
        cneg    x23, x19, cc
        subs    x19, x20, x13
        lsl     x25, x8, #9
        eor     x8, x7, x4
        cneg    x20, x19, cc
        umulh   x7, x23, x20
        cinv    x19, x17, cc
        subs    x17, x15, x10
        csetm   x15, cc
        stp     x25, x24, [sp, #32]
        cneg    x24, x17, cc
        mul     x20, x23, x20
        subs    x25, x5, x13
        cneg    x13, x25, cc
        cinv    x15, x15, cc
        mul     x25, x24, x13
        subs    x21, x21, x10
        csetm   x23, cc
        cneg    x17, x21, cc
        subs    x21, x5, x16
        umulh   x13, x24, x13
        cinv    x10, x23, cc
        cneg    x23, x21, cc
        cmn     x4, #0x1
        adcs    x14, x14, x8
        eor     x21, x3, x4
        adcs    x21, x22, x21
        eor     x5, x20, x19
        adcs    x24, x12, x4
        mul     x12, x17, x23
        eor     x8, x25, x15
        adc     x25, x6, x4
        cmn     x15, #0x1
        adcs    x6, x9, x8
        ldp     x20, x8, [x2, #48]
        eor     x9, x13, x15
        adcs    x4, x26, x9
        umulh   x26, x17, x23
        ldp     x17, x13, [x1, #48]
        adcs    x9, x14, x15
        adcs    x16, x21, x15
        adcs    x14, x24, x15
        eor     x21, x7, x19
        mul     x23, x17, x20
        adc     x24, x25, x15
        cmn     x19, #0x1
        adcs    x7, x4, x5
        adcs    x9, x9, x21
        umulh   x3, x13, x8
        adcs    x16, x16, x19
        adcs    x22, x14, x19
        eor     x5, x12, x10
        adc     x12, x24, x19
        cmn     x10, #0x1
        adcs    x19, x7, x5
        eor     x14, x26, x10
        mov     x7, v28.d[1]
        adcs    x24, x9, x14
        extr    x4, x19, x6, #55
        umulh   x15, x17, x20
        mov     x14, v18.d[1]
        lsr     x9, x19, #55
        adcs    x5, x16, x10
        mov     x16, v18.d[0]
        adcs    x19, x22, x10
        str     x9, [sp, #64]
        extr    x25, x6, x11, #55
        adc     x21, x12, x10
        subs    x26, x17, x13
        stp     x25, x4, [sp, #48]
        stp     x19, x21, [sp, #16]
        csetm   x6, cc
        cneg    x4, x26, cc
        mul     x19, x13, x8
        subs    x11, x8, x20
        stp     x24, x5, [sp]
        ldp     x21, x10, [x1, #32]
        cinv    x12, x6, cc
        cneg    x6, x11, cc
        mov     x9, v28.d[0]
        umulh   x25, x4, x6
        adds    x22, x7, x16
        ldp     x16, x5, [x2, #32]
        adcs    x14, x23, x14
        adcs    x11, x19, x15
        adc     x24, x3, xzr
        adds    x3, x22, x9
        adcs    x15, x14, x22
        mul     x22, x4, x6
        adcs    x6, x11, x14
        adcs    x4, x24, x11
        eor     x14, x25, x12
        adc     x26, xzr, x24
        subs    x7, x21, x10
        csetm   x23, cc
        cneg    x19, x7, cc
        subs    x24, x5, x16
        cneg    x11, x24, cc
        cinv    x7, x23, cc
        adds    x25, x15, x9
        eor     x23, x22, x12
        adcs    x22, x6, x3
        mul     x24, x19, x11
        adcs    x15, x4, x15
        adcs    x6, x26, x6
        umulh   x19, x19, x11
        adcs    x11, xzr, x4
        adc     x26, xzr, x26
        cmn     x12, #0x1
        adcs    x4, x6, x23
        eor     x6, x24, x7
        adcs    x14, x11, x14
        adc     x26, x26, x12
        subs    x11, x10, x13
        cneg    x12, x11, cc
        csetm   x11, cc
        eor     x19, x19, x7
        subs    x24, x8, x5
        cinv    x11, x11, cc
        cneg    x24, x24, cc
        cmn     x7, #0x1
        adcs    x3, x3, x6
        mul     x23, x12, x24
        adcs    x25, x25, x19
        adcs    x6, x22, x7
        umulh   x19, x12, x24
        adcs    x22, x15, x7
        adcs    x12, x4, x7
        eor     x24, x23, x11
        adcs    x4, x14, x7
        adc     x26, x26, x7
        eor     x19, x19, x11
        subs    x14, x21, x17
        cneg    x7, x14, cc
        csetm   x14, cc
        subs    x23, x20, x16
        cinv    x14, x14, cc
        cneg    x23, x23, cc
        cmn     x11, #0x1
        adcs    x22, x22, x24
        mul     x24, x7, x23
        adcs    x15, x12, x19
        adcs    x4, x4, x11
        adc     x19, x26, x11
        umulh   x26, x7, x23
        subs    x7, x21, x13
        eor     x11, x24, x14
        cneg    x23, x7, cc
        csetm   x12, cc
        subs    x7, x8, x16
        cneg    x7, x7, cc
        cinv    x12, x12, cc
        cmn     x14, #0x1
        eor     x26, x26, x14
        adcs    x11, x25, x11
        mul     x25, x23, x7
        adcs    x26, x6, x26
        adcs    x6, x22, x14
        adcs    x24, x15, x14
        umulh   x23, x23, x7
        adcs    x4, x4, x14
        adc     x22, x19, x14
        eor     x14, x25, x12
        eor     x7, x23, x12
        cmn     x12, #0x1
        adcs    x14, x26, x14
        ldp     x19, x25, [x2]
        ldp     x15, x23, [x2, #16]
        adcs    x26, x6, x7
        adcs    x24, x24, x12
        adcs    x7, x4, x12
        adc     x4, x22, x12
        subs    x19, x19, x16
        ldp     x16, x22, [x1]
        sbcs    x6, x25, x5
        ldp     x12, x25, [x1, #16]
        sbcs    x15, x15, x20
        sbcs    x8, x23, x8
        csetm   x23, cc
        subs    x21, x21, x16
        eor     x16, x19, x23
        sbcs    x19, x10, x22
        eor     x22, x6, x23
        eor     x8, x8, x23
        sbcs    x6, x17, x12
        sbcs    x13, x13, x25
        csetm   x12, cc
        subs    x10, x10, x17
        cneg    x17, x10, cc
        csetm   x25, cc
        subs    x5, x20, x5
        eor     x10, x19, x12
        cneg    x19, x5, cc
        eor     x20, x15, x23
        eor     x21, x21, x12
        cinv    x15, x25, cc
        mul     x25, x17, x19
        subs    x16, x16, x23
        sbcs    x5, x22, x23
        eor     x6, x6, x12
        sbcs    x20, x20, x23
        eor     x22, x13, x12
        sbc     x8, x8, x23
        subs    x21, x21, x12
        umulh   x19, x17, x19
        sbcs    x10, x10, x12
        sbcs    x17, x6, x12
        eor     x6, x19, x15
        eor     x19, x25, x15
        umulh   x25, x17, x20
        sbc     x13, x22, x12
        cmn     x15, #0x1
        adcs    x22, x14, x19
        adcs    x19, x26, x6
        ldp     x6, x26, [sp]
        adcs    x14, x24, x15
        umulh   x24, x21, x16
        adcs    x7, x7, x15
        adc     x15, x4, x15
        adds    x4, x9, x6
        eor     x9, x23, x12
        adcs    x12, x3, x26
        stp     x4, x12, [sp]
        ldp     x4, x26, [sp, #16]
        umulh   x12, x10, x5
        ldp     x6, x23, [sp, #32]
        adcs    x3, x11, x4
        mul     x4, x13, x8
        adcs    x26, x22, x26
        ldp     x22, x11, [sp, #48]
        adcs    x6, x19, x6
        stp     x3, x26, [sp, #16]
        mul     x26, x10, x5
        adcs    x14, x14, x23
        stp     x6, x14, [sp, #32]
        ldr     x6, [sp, #64]
        adcs    x22, x7, x22
        adcs    x14, x15, x11
        mul     x11, x17, x20
        adc     x19, x6, xzr
        stp     x22, x14, [sp, #48]
        adds    x14, x26, x24
        str     x19, [sp, #64]
        umulh   x19, x13, x8
        adcs    x7, x11, x12
        adcs    x22, x4, x25
        mul     x6, x21, x16
        adc     x19, x19, xzr
        subs    x11, x17, x13
        cneg    x12, x11, cc
        csetm   x11, cc
        subs    x24, x8, x20
        cinv    x11, x11, cc
        cneg    x24, x24, cc
        adds    x4, x14, x6
        adcs    x14, x7, x14
        mul     x3, x12, x24
        adcs    x7, x22, x7
        adcs    x22, x19, x22
        umulh   x12, x12, x24
        adc     x24, xzr, x19
        adds    x19, x14, x6
        eor     x3, x3, x11
        adcs    x26, x7, x4
        adcs    x14, x22, x14
        adcs    x25, x24, x7
        adcs    x23, xzr, x22
        eor     x7, x12, x11
        adc     x12, xzr, x24
        subs    x22, x21, x10
        cneg    x24, x22, cc
        csetm   x22, cc
        subs    x15, x5, x16
        cinv    x22, x22, cc
        cneg    x15, x15, cc
        cmn     x11, #0x1
        adcs    x3, x25, x3
        mul     x25, x24, x15
        adcs    x23, x23, x7
        adc     x11, x12, x11
        subs    x7, x10, x13
        umulh   x15, x24, x15
        cneg    x12, x7, cc
        csetm   x7, cc
        eor     x24, x25, x22
        eor     x25, x15, x22
        cmn     x22, #0x1
        adcs    x24, x4, x24
        adcs    x19, x19, x25
        adcs    x15, x26, x22
        adcs    x4, x14, x22
        adcs    x26, x3, x22
        adcs    x25, x23, x22
        adc     x23, x11, x22
        subs    x14, x21, x17
        cneg    x3, x14, cc
        csetm   x11, cc
        subs    x14, x8, x5
        cneg    x14, x14, cc
        cinv    x7, x7, cc
        subs    x13, x21, x13
        cneg    x21, x13, cc
        csetm   x13, cc
        mul     x22, x12, x14
        subs    x8, x8, x16
        cinv    x13, x13, cc
        umulh   x14, x12, x14
        cneg    x12, x8, cc
        subs    x8, x20, x16
        cneg    x8, x8, cc
        cinv    x16, x11, cc
        eor     x22, x22, x7
        cmn     x7, #0x1
        eor     x14, x14, x7
        adcs    x4, x4, x22
        mul     x11, x3, x8
        adcs    x22, x26, x14
        adcs    x14, x25, x7
        eor     x25, x24, x9
        adc     x26, x23, x7
        umulh   x7, x3, x8
        subs    x17, x10, x17
        cneg    x24, x17, cc
        eor     x3, x11, x16
        csetm   x11, cc
        subs    x20, x20, x5
        cneg    x5, x20, cc
        cinv    x11, x11, cc
        cmn     x16, #0x1
        mul     x17, x21, x12
        eor     x8, x7, x16
        adcs    x10, x19, x3
        and     x19, x9, #0x1ff
        adcs    x20, x15, x8
        umulh   x15, x21, x12
        eor     x12, x10, x9
        eor     x8, x6, x9
        adcs    x6, x4, x16
        adcs    x4, x22, x16
        adcs    x21, x14, x16
        adc     x7, x26, x16
        mul     x10, x24, x5
        cmn     x13, #0x1
        ldp     x3, x14, [x1]
        eor     x17, x17, x13
        umulh   x5, x24, x5
        adcs    x20, x20, x17
        eor     x17, x15, x13
        adcs    x16, x6, x17
        eor     x22, x10, x11
        adcs    x23, x4, x13
        extr    x10, x14, x3, #52
        and     x26, x3, #0xfffffffffffff
        adcs    x24, x21, x13
        and     x15, x10, #0xfffffffffffff
        adc     x6, x7, x13
        cmn     x11, #0x1
        adcs    x17, x20, x22
        eor     x4, x5, x11
        ldp     x21, x10, [sp]
        adcs    x7, x16, x4
        eor     x16, x17, x9
        eor     x13, x7, x9
        ldp     x3, x17, [sp, #16]
        adcs    x7, x23, x11
        eor     x23, x7, x9
        ldp     x5, x22, [sp, #32]
        adcs    x7, x24, x11
        adc     x24, x6, x11
        ldr     x6, [x2, #64]
        adds    x20, x8, x21
        lsl     x11, x20, #9
        eor     x4, x7, x9
        orr     x7, x11, x19
        eor     x8, x24, x9
        adcs    x11, x25, x10
        mul     x26, x6, x26
        ldp     x19, x24, [sp, #48]
        adcs    x12, x12, x3
        adcs    x16, x16, x17
        adcs    x9, x13, x5
        ldr     x25, [sp, #64]
        extr    x20, x11, x20, #55
        adcs    x13, x23, x22
        adcs    x4, x4, x19
        extr    x23, x12, x11, #55
        adcs    x8, x8, x24
        adc     x11, x25, xzr
        adds    x21, x9, x21
        extr    x9, x16, x12, #55
        lsr     x12, x16, #55
        adcs    x10, x13, x10
        mul     x15, x6, x15
        adcs    x13, x4, x3
        ldp     x16, x4, [x2]
        ldr     x3, [x1, #64]
        adcs    x17, x8, x17
        adcs    x5, x5, x7
        adcs    x20, x22, x20
        adcs    x8, x19, x23
        and     x22, x16, #0xfffffffffffff
        ldp     x19, x7, [x1, #16]
        adcs    x9, x24, x9
        extr    x24, x4, x16, #52
        adc     x16, x12, x25
        mul     x22, x3, x22
        and     x25, x24, #0xfffffffffffff
        extr    x14, x19, x14, #40
        and     x12, x14, #0xfffffffffffff
        extr    x23, x7, x19, #28
        ldp     x19, x24, [x2, #16]
        mul     x14, x3, x25
        and     x23, x23, #0xfffffffffffff
        add     x22, x26, x22
        lsl     x11, x11, #48
        lsr     x26, x22, #52
        lsl     x25, x22, #12
        mul     x22, x6, x12
        extr    x12, x19, x4, #40
        add     x4, x15, x14
        mul     x15, x6, x23
        add     x4, x4, x26
        extr    x23, x24, x19, #28
        ldp     x14, x19, [x1, #32]
        and     x26, x12, #0xfffffffffffff
        extr    x12, x4, x25, #12
        and     x25, x23, #0xfffffffffffff
        adds    x21, x21, x12
        mul     x12, x3, x26
        extr    x23, x14, x7, #16
        and     x23, x23, #0xfffffffffffff
        mul     x7, x3, x25
        ldp     x25, x26, [x2, #32]
        add     x12, x22, x12
        extr    x22, x19, x14, #56
        mul     x23, x6, x23
        lsr     x14, x14, #4
        extr    x24, x25, x24, #16
        add     x7, x15, x7
        and     x15, x24, #0xfffffffffffff
        and     x22, x22, #0xfffffffffffff
        lsr     x24, x4, #52
        mul     x15, x3, x15
        and     x14, x14, #0xfffffffffffff
        add     x12, x12, x24
        lsl     x24, x4, #12
        lsr     x4, x12, #52
        extr    x24, x12, x24, #24
        adcs    x10, x10, x24
        lsl     x24, x12, #12
        add     x12, x7, x4
        mul     x22, x6, x22
        add     x4, x23, x15
        extr    x7, x12, x24, #36
        adcs    x13, x13, x7
        lsl     x15, x12, #12
        add     x7, x4, x11
        lsr     x24, x12, #52
        ldp     x23, x11, [x2, #48]
        add     x4, x7, x24
        mul     x12, x6, x14
        extr    x7, x26, x25, #56
        extr    x14, x4, x15, #48
        and     x2, x7, #0xfffffffffffff
        extr    x24, x11, x23, #32
        ldp     x15, x7, [x1, #48]
        and     x1, x24, #0xfffffffffffff
        lsr     x24, x4, #52
        mul     x2, x3, x2
        extr    x26, x23, x26, #44
        lsr     x23, x25, #4
        and     x23, x23, #0xfffffffffffff
        and     x25, x26, #0xfffffffffffff
        extr    x26, x7, x15, #32
        extr    x19, x15, x19, #44
        mul     x23, x3, x23
        and     x15, x26, #0xfffffffffffff
        lsl     x26, x4, #12
        and     x4, x19, #0xfffffffffffff
        lsr     x11, x11, #20
        mul     x19, x6, x4
        adcs    x17, x17, x14
        add     x14, x22, x2
        add     x22, x12, x23
        lsr     x7, x7, #20
        add     x22, x22, x24
        extr    x2, x22, x26, #60
        mul     x24, x3, x25
        lsr     x22, x22, #52
        add     x14, x14, x22
        lsl     x22, x2, #8
        extr    x22, x14, x22, #8
        lsl     x2, x14, #12
        mul     x1, x3, x1
        adcs    x12, x5, x22
        mul     x5, x6, x15
        and     x26, x10, x13
        and     x4, x26, x17
        add     x23, x19, x24
        lsr     x14, x14, #52
        mul     x22, x3, x11
        add     x11, x23, x14
        extr    x25, x11, x2, #20
        lsl     x19, x11, #12
        adcs    x25, x20, x25
        and     x14, x4, x12
        add     x1, x5, x1
        and     x14, x14, x25
        mul     x15, x6, x7
        add     x26, x15, x22
        mul     x6, x6, x3
        lsr     x22, x11, #52
        add     x4, x1, x22
        lsr     x1, x4, #52
        extr    x3, x4, x19, #32
        lsl     x15, x4, #12
        add     x7, x26, x1
        adcs    x23, x8, x3
        extr    x20, x7, x15, #44
        and     x3, x14, x23
        lsr     x19, x7, #44
        adcs    x7, x9, x20
        add     x11, x6, x19
        adc     x4, x16, x11
        lsr     x14, x4, #9
        cmp     xzr, xzr
        and     x15, x3, x7
        orr     x3, x4, #0xfffffffffffffe00
        adcs    xzr, x21, x14
        adcs    xzr, x15, xzr
        adcs    xzr, x3, xzr
        adcs    x11, x21, x14
        and     x14, x11, #0x1ff
        adcs    x1, x10, xzr
        extr    x10, x1, x11, #9
        str     x14, [x0, #64]
        adcs    x14, x13, xzr
        extr    x11, x14, x1, #9
        adcs    x1, x17, xzr
        extr    x4, x1, x14, #9
        stp     x10, x11, [x0]
        adcs    x11, x12, xzr
        extr    x14, x11, x1, #9
        adcs    x10, x25, xzr
        extr    x11, x10, x11, #9
        stp     x4, x14, [x0, #16]
        adcs    x14, x23, xzr
        extr    x10, x14, x10, #9
        adcs    x1, x7, xzr
        stp     x11, x10, [x0, #32]
        extr    x14, x1, x14, #9
        adc     x10, x3, xzr
        extr    x26, x10, x1, #9
        stp     x14, x26, [x0, #48]
        CFI_INC_SP(80)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_mul_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sqr_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sqr_p521:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        ldr     q23, [x1, #32]
        ldp     x9, x2, [x1, #32]
        ldr     q16, [x1, #32]
        ldr     q20, [x1, #48]
        ldp     x6, x13, [x1, #48]
        rev64   v2.4S, v23.4S
        mul     x14, x9, x2
        ldr     q31, [x1, #48]
        subs    x22, x9, x2
        uzp2    v26.4S, v23.4S, v23.4S
        mul     v30.4S, v2.4S, v16.4S
        xtn     v0.2S, v20.2D
        csetm   x12, cc
        xtn     v21.2S, v16.2D
        xtn     v23.2S, v23.2D
        umulh   x10, x9, x6
        rev64   v27.4S, v31.4S
        umull   v2.2D, v21.2S, v26.2S
        cneg    x23, x22, cc
        uaddlp  v25.2D, v30.4S
        umull   v18.2D, v21.2S, v23.2S
        mul     x22, x9, x6
        mul     v6.4S, v27.4S, v20.4S
        uzp2    v17.4S, v20.4S, v20.4S
        shl     v20.2D, v25.2D, #32
        uzp2    v27.4S, v31.4S, v31.4S
        mul     x16, x2, x13
        umlal   v20.2D, v21.2S, v23.2S
        usra    v2.2D, v18.2D, #32
        adds    x8, x22, x10
        umull   v25.2D, v17.2S, v27.2S
        xtn     v31.2S, v31.2D
        movi    v1.2D, #0xffffffff
        adc     x3, x10, xzr
        umulh   x21, x2, x13
        uzp2    v21.4S, v16.4S, v16.4S
        umull   v18.2D, v0.2S, v27.2S
        subs    x19, x13, x6
        and     v7.16B, v2.16B, v1.16B
        umull   v27.2D, v0.2S, v31.2S
        cneg    x20, x19, cc
        movi    v30.2D, #0xffffffff
        umull   v16.2D, v21.2S, v26.2S
        umlal   v7.2D, v21.2S, v23.2S
        mul     x19, x23, x20
        cinv    x7, x12, cc
        uaddlp  v6.2D, v6.4S
        eor     x12, x19, x7
        adds    x11, x8, x16
        umulh   x10, x23, x20
        ldr     q1, [x1]
        usra    v16.2D, v2.2D, #32
        adcs    x19, x3, x21
        shl     v2.2D, v6.2D, #32
        adc     x20, x21, xzr
        adds    x17, x19, x16
        usra    v18.2D, v27.2D, #32
        adc     x19, x20, xzr
        cmn     x7, #0x1
        umlal   v2.2D, v0.2S, v31.2S
        umulh   x16, x9, x2
        adcs    x8, x11, x12
        usra    v16.2D, v7.2D, #32
        ldr     x12, [x1, #64]
        eor     x20, x10, x7
        umulh   x10, x6, x13
        mov     x23, v2.d[0]
        mov     x3, v2.d[1]
        adcs    x21, x17, x20
        usra    v25.2D, v18.2D, #32
        and     v23.16B, v18.16B, v30.16B
        adc     x7, x19, x7
        adds    x22, x22, x22
        ldr     q7, [x1, #16]
        adcs    x17, x8, x8
        umlal   v23.2D, v17.2S, v31.2S
        mov     x19, v16.d[0]
        mul     x11, x12, x12
        ldr     q4, [x1]
        usra    v25.2D, v23.2D, #32
        add     x5, x12, x12
        adcs    x15, x21, x21
        ldr     q28, [x1]
        mov     x12, v20.d[1]
        adcs    x24, x7, x7
        mov     x21, v16.d[1]
        adc     x4, xzr, xzr
        adds    x19, x19, x14
        ldr     q18, [x1, #16]
        xtn     v26.2S, v1.2D
        adcs    x8, x12, x16
        adc     x21, x21, xzr
        adds    x7, x19, x14
        xtn     v23.2S, v7.2D
        rev64   v21.4S, v28.4S
        adcs    x12, x8, x16
        ldp     x20, x19, [x1]
        mov     x16, v25.d[1]
        xtn     v22.2S, v28.2D
        adc     x14, x21, xzr
        adds    x8, x22, x12
        uzp2    v24.4S, v28.4S, v28.4S
        rev64   v28.4S, v18.4S
        mul     x12, x6, x13
        mul     v16.4S, v21.4S, v1.4S
        shrn    v31.2S, v7.2D, #32
        adcs    x22, x17, x14
        mov     x14, v25.d[0]
        and     x21, x20, #0xfffffffffffff
        umull   v17.2D, v26.2S, v24.2S
        ldr     q2, [x1, #32]
        adcs    x17, x15, xzr
        ldr     q30, [x1, #48]
        umull   v7.2D, v26.2S, v22.2S
        adcs    x15, x24, xzr
        ldr     q0, [x1, #16]
        movi    v6.2D, #0xffffffff
        adc     x4, x4, xzr
        adds    x14, x14, x12
        uzp1    v27.4S, v18.4S, v4.4S
        uzp2    v19.4S, v1.4S, v1.4S
        adcs    x24, x3, x10
        mul     x3, x5, x21
        umull   v29.2D, v23.2S, v31.2S
        ldr     q5, [x1]
        adc     x21, x16, xzr
        adds    x16, x14, x12
        extr    x12, x19, x20, #52
        umull   v18.2D, v19.2S, v24.2S
        adcs    x24, x24, x10
        and     x10, x12, #0xfffffffffffff
        ldp     x14, x12, [x1, #16]
        usra    v17.2D, v7.2D, #32
        adc     x21, x21, xzr
        adds    x23, x23, x17
        mul     x17, x5, x10
        shl     v21.2D, v29.2D, #33
        lsl     x10, x3, #12
        lsr     x1, x3, #52
        rev64   v29.4S, v2.4S
        uaddlp  v25.2D, v16.4S
        add     x17, x17, x1
        adcs    x16, x16, x15
        extr    x3, x14, x19, #40
        mov     x15, v20.d[0]
        extr    x10, x17, x10, #12
        and     x3, x3, #0xfffffffffffff
        shl     v3.2D, v25.2D, #32
        and     v6.16B, v17.16B, v6.16B
        mul     x1, x5, x3
        usra    v18.2D, v17.2D, #32
        adcs    x3, x24, x4
        extr    x4, x12, x14, #28
        umlal   v6.2D, v19.2S, v22.2S
        xtn     v20.2S, v2.2D
        umlal   v3.2D, v26.2S, v22.2S
        movi    v26.2D, #0xffffffff
        lsr     x24, x17, #52
        and     x4, x4, #0xfffffffffffff
        uzp2    v19.4S, v2.4S, v2.4S
        add     x1, x1, x24
        mul     x24, x5, x4
        lsl     x4, x17, #12
        xtn     v24.2S, v5.2D
        extr    x17, x1, x4, #24
        adc     x21, x21, xzr
        umlal   v21.2D, v23.2S, v23.2S
        adds    x4, x15, x10
        lsl     x10, x1, #12
        adcs    x15, x7, x17
        mul     v23.4S, v28.4S, v4.4S
        and     x7, x4, #0x1ff
        lsr     x17, x1, #52
        umulh   x1, x19, x12
        uzp2    v17.4S, v5.4S, v5.4S
        extr    x4, x15, x4, #9
        add     x24, x24, x17
        mul     v29.4S, v29.4S, v5.4S
        extr    x17, x24, x10, #36
        extr    x10, x9, x12, #16
        uzp1    v28.4S, v4.4S, v4.4S
        adcs    x17, x8, x17
        and     x8, x10, #0xfffffffffffff
        umull   v16.2D, v24.2S, v20.2S
        extr    x10, x17, x15, #9
        mul     x15, x5, x8
        stp     x4, x10, [x0]
        lsl     x4, x24, #12
        lsr     x8, x9, #4
        uaddlp  v4.2D, v23.4S
        and     x8, x8, #0xfffffffffffff
        umull   v23.2D, v24.2S, v19.2S
        mul     x8, x5, x8
        extr    x10, x2, x9, #56
        lsr     x24, x24, #52
        and     x10, x10, #0xfffffffffffff
        add     x15, x15, x24
        extr    x4, x15, x4, #48
        mul     x24, x5, x10
        lsr     x10, x15, #52
        usra    v23.2D, v16.2D, #32
        add     x10, x8, x10
        shl     v4.2D, v4.2D, #32
        adcs    x22, x22, x4
        extr    x4, x6, x2, #44
        lsl     x15, x15, #12
        lsr     x8, x10, #52
        extr    x15, x10, x15, #60
        and     x10, x4, #0xfffffffffffff
        umlal   v4.2D, v28.2S, v27.2S
        add     x8, x24, x8
        extr    x4, x13, x6, #32
        mul     x24, x5, x10
        uzp2    v16.4S, v30.4S, v30.4S
        lsl     x10, x15, #8
        rev64   v28.4S, v30.4S
        and     x15, x4, #0xfffffffffffff
        extr    x4, x8, x10, #8
        mul     x10, x5, x15
        lsl     x15, x8, #12
        adcs    x23, x23, x4
        lsr     x4, x8, #52
        lsr     x8, x13, #20
        add     x4, x24, x4
        mul     x8, x5, x8
        lsr     x24, x4, #52
        extr    x15, x4, x15, #20
        lsl     x4, x4, #12
        add     x10, x10, x24
        adcs    x15, x16, x15
        extr    x4, x10, x4, #32
        umulh   x5, x20, x14
        adcs    x3, x3, x4
        usra    v18.2D, v6.2D, #32
        lsl     x16, x10, #12
        extr    x24, x15, x23, #9
        lsr     x10, x10, #52
        uzp2    v27.4S, v0.4S, v0.4S
        add     x8, x8, x10
        extr    x10, x3, x15, #9
        extr    x4, x22, x17, #9
        and     v25.16B, v23.16B, v26.16B
        lsr     x17, x8, #44
        extr    x15, x8, x16, #44
        extr    x16, x23, x22, #9
        xtn     v7.2S, v30.2D
        mov     x8, v4.d[0]
        stp     x24, x10, [x0, #32]
        uaddlp  v30.2D, v29.4S
        stp     x4, x16, [x0, #16]
        umulh   x24, x20, x19
        adcs    x15, x21, x15
        adc     x16, x11, x17
        subs    x11, x20, x19
        xtn     v5.2S, v0.2D
        csetm   x17, cc
        extr    x3, x15, x3, #9
        mov     x22, v4.d[1]
        cneg    x21, x11, cc
        subs    x10, x12, x14
        mul     v31.4S, v28.4S, v0.4S
        cneg    x10, x10, cc
        cinv    x11, x17, cc
        shl     v4.2D, v30.2D, #32
        umull   v28.2D, v5.2S, v16.2S
        extr    x23, x16, x15, #9
        adds    x4, x8, x5
        mul     x17, x21, x10
        umull   v22.2D, v5.2S, v7.2S
        adc     x15, x5, xzr
        adds    x4, x4, x22
        uaddlp  v2.2D, v31.4S
        lsr     x5, x16, #9
        adcs    x16, x15, x1
        mov     x15, v18.d[0]
        adc     x1, x1, xzr
        umulh   x10, x21, x10
        adds    x22, x16, x22
        umlal   v4.2D, v24.2S, v20.2S
        umull   v30.2D, v27.2S, v16.2S
        stp     x3, x23, [x0, #48]
        add     x3, x7, x5
        adc     x16, x1, xzr
        usra    v28.2D, v22.2D, #32
        mul     x23, x20, x19
        eor     x1, x17, x11
        cmn     x11, #0x1
        mov     x17, v18.d[1]
        umull   v18.2D, v17.2S, v19.2S
        adcs    x7, x4, x1
        eor     x1, x10, x11
        umlal   v25.2D, v17.2S, v20.2S
        movi    v16.2D, #0xffffffff
        adcs    x22, x22, x1
        usra    v18.2D, v23.2D, #32
        umulh   x4, x14, x14
        adc     x1, x16, x11
        adds    x10, x8, x8
        shl     v23.2D, v2.2D, #32
        str     x3, [x0, #64]
        adcs    x5, x7, x7
        and     v16.16B, v28.16B, v16.16B
        usra    v30.2D, v28.2D, #32
        adcs    x7, x22, x22
        mov     x21, v3.d[1]
        adcs    x11, x1, x1
        umlal   v16.2D, v27.2S, v7.2S
        adc     x22, xzr, xzr
        adds    x16, x15, x23
        mul     x8, x14, x12
        umlal   v23.2D, v5.2S, v7.2S
        usra    v18.2D, v25.2D, #32
        umulh   x15, x14, x12
        adcs    x21, x21, x24
        usra    v30.2D, v16.2D, #32
        adc     x1, x17, xzr
        adds    x3, x16, x23
        adcs    x21, x21, x24
        adc     x1, x1, xzr
        adds    x24, x10, x21
        umulh   x21, x12, x12
        adcs    x16, x5, x1
        adcs    x10, x7, xzr
        mov     x17, v21.d[1]
        adcs    x23, x11, xzr
        adc     x5, x22, xzr
        adds    x1, x4, x8
        adcs    x22, x17, x15
        ldp     x17, x4, [x0]
        mov     x11, v21.d[0]
        adc     x21, x21, xzr
        adds    x1, x1, x8
        adcs    x15, x22, x15
        adc     x8, x21, xzr
        adds    x22, x11, x10
        mov     x21, v3.d[0]
        adcs    x11, x1, x23
        ldp     x1, x10, [x0, #16]
        adcs    x15, x15, x5
        adc     x7, x8, xzr
        adds    x8, x17, x21
        mov     x23, v4.d[1]
        ldp     x5, x21, [x0, #32]
        adcs    x17, x4, x3
        ldr     x4, [x0, #64]
        mov     x3, v18.d[0]
        adcs    x24, x1, x24
        stp     x8, x17, [x0]
        adcs    x17, x10, x16
        ldp     x1, x16, [x0, #48]
        adcs    x5, x5, x22
        adcs    x8, x21, x11
        stp     x5, x8, [x0, #32]
        adcs    x1, x1, x15
        mov     x15, v23.d[1]
        adcs    x21, x16, x7
        stp     x1, x21, [x0, #48]
        adc     x10, x4, xzr
        subs    x7, x14, x12
        mov     x16, v18.d[1]
        cneg    x5, x7, cc
        csetm   x4, cc
        subs    x11, x13, x6
        mov     x8, v23.d[0]
        cneg    x7, x11, cc
        cinv    x21, x4, cc
        mov     x11, v30.d[0]
        adds    x4, x23, x3
        mul     x22, x5, x7
        mov     x23, v30.d[1]
        adcs    x8, x8, x16
        adcs    x16, x15, x11
        adc     x11, x23, xzr
        umulh   x3, x5, x7
        stp     x24, x17, [x0, #16]
        mov     x5, v4.d[0]
        subs    x15, x20, x19
        cneg    x7, x15, cc
        str     x10, [x0, #64]
        csetm   x1, cc
        subs    x24, x2, x9
        cneg    x17, x24, cc
        cinv    x15, x1, cc
        adds    x23, x4, x5
        umulh   x1, x7, x17
        adcs    x24, x8, x4
        adcs    x10, x16, x8
        eor     x8, x22, x21
        adcs    x16, x11, x16
        mul     x22, x7, x17
        eor     x17, x1, x15
        adc     x1, xzr, x11
        adds    x11, x24, x5
        eor     x7, x3, x21
        adcs    x3, x10, x23
        adcs    x24, x16, x24
        adcs    x4, x1, x10
        eor     x10, x22, x15
        adcs    x16, xzr, x16
        adc     x1, xzr, x1
        cmn     x21, #0x1
        adcs    x8, x4, x8
        adcs    x22, x16, x7
        adc     x7, x1, x21
        subs    x21, x19, x12
        csetm   x4, cc
        cneg    x1, x21, cc
        subs    x21, x13, x2
        cinv    x16, x4, cc
        cneg    x4, x21, cc
        cmn     x15, #0x1
        adcs    x21, x23, x10
        mul     x23, x1, x4
        adcs    x11, x11, x17
        adcs    x3, x3, x15
        umulh   x1, x1, x4
        adcs    x24, x24, x15
        adcs    x8, x8, x15
        adcs    x22, x22, x15
        eor     x17, x23, x16
        adc     x15, x7, x15
        subs    x7, x20, x14
        cneg    x7, x7, cc
        csetm   x4, cc
        subs    x10, x20, x12
        cneg    x23, x10, cc
        csetm   x10, cc
        subs    x12, x6, x9
        cinv    x20, x4, cc
        cneg    x12, x12, cc
        cmn     x16, #0x1
        eor     x1, x1, x16
        adcs    x17, x24, x17
        mul     x4, x7, x12
        adcs    x8, x8, x1
        umulh   x1, x7, x12
        adcs    x24, x22, x16
        adc     x7, x15, x16
        subs    x12, x13, x9
        cneg    x12, x12, cc
        cinv    x13, x10, cc
        subs    x19, x19, x14
        mul     x9, x23, x12
        cneg    x19, x19, cc
        csetm   x10, cc
        eor     x16, x1, x20
        subs    x22, x6, x2
        umulh   x12, x23, x12
        eor     x1, x4, x20
        cinv    x4, x10, cc
        cneg    x22, x22, cc
        cmn     x20, #0x1
        adcs    x15, x11, x1
        eor     x6, x12, x13
        adcs    x10, x3, x16
        adcs    x17, x17, x20
        eor     x23, x9, x13
        adcs    x2, x8, x20
        mul     x11, x19, x22
        adcs    x24, x24, x20
        adc     x7, x7, x20
        cmn     x13, #0x1
        adcs    x3, x10, x23
        umulh   x22, x19, x22
        adcs    x17, x17, x6
        eor     x12, x22, x4
        extr    x22, x15, x21, #63
        adcs    x8, x2, x13
        extr    x21, x21, x5, #63
        ldp     x16, x23, [x0]
        adcs    x20, x24, x13
        eor     x1, x11, x4
        adc     x6, x7, x13
        cmn     x4, #0x1
        ldp     x2, x7, [x0, #16]
        adcs    x1, x3, x1
        extr    x19, x1, x15, #63
        adcs    x14, x17, x12
        extr    x1, x14, x1, #63
        lsl     x17, x5, #1
        adcs    x8, x8, x4
        extr    x12, x8, x14, #8
        ldp     x15, x11, [x0, #32]
        adcs    x9, x20, x4
        adc     x3, x6, x4
        adds    x16, x12, x16
        extr    x6, x9, x8, #8
        ldp     x14, x12, [x0, #48]
        extr    x8, x3, x9, #8
        adcs    x20, x6, x23
        ldr     x24, [x0, #64]
        lsr     x6, x3, #8
        adcs    x8, x8, x2
        and     x2, x1, #0x1ff
        and     x1, x20, x8
        adcs    x4, x6, x7
        adcs    x3, x17, x15
        and     x1, x1, x4
        adcs    x9, x21, x11
        and     x1, x1, x3
        adcs    x6, x22, x14
        and     x1, x1, x9
        and     x21, x1, x6
        adcs    x14, x19, x12
        adc     x1, x24, x2
        cmp     xzr, xzr
        orr     x12, x1, #0xfffffffffffffe00
        lsr     x1, x1, #9
        adcs    xzr, x16, x1
        and     x21, x21, x14
        adcs    xzr, x21, xzr
        adcs    xzr, x12, xzr
        adcs    x21, x16, x1
        adcs    x1, x20, xzr
        adcs    x19, x8, xzr
        stp     x21, x1, [x0]
        adcs    x1, x4, xzr
        adcs    x21, x3, xzr
        stp     x19, x1, [x0, #16]
        adcs    x1, x9, xzr
        stp     x21, x1, [x0, #32]
        adcs    x21, x6, xzr
        adcs    x1, x14, xzr
        stp     x21, x1, [x0, #48]
        adc     x1, x12, xzr
        and     x1, x1, #0x1ff
        str     x1, [x0, #64]
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sqr_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521:
        CFI_START
        ldp     x5, x6, [x1]
        ldp     x4, x3, [x2]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x1, #16]
        ldp     x4, x3, [x2, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x1, #32]
        ldp     x4, x3, [x2, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        ldp     x11, x12, [x1, #48]
        ldp     x4, x3, [x2, #48]
        sbcs    x11, x11, x4
        sbcs    x12, x12, x3
        ldr     x13, [x1, #64]
        ldr     x4, [x2, #64]
        sbcs    x13, x13, x4
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbcs    x10, x10, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        and     x13, x13, #0x1ff
        stp     x5, x6, [x0]
        stp     x7, x8, [x0, #16]
        stp     x9, x10, [x0, #32]
        stp     x11, x12, [x0, #48]
        str     x13, [x0, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jadd_local_sub_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_PUSH2(x27,x28)
        CFI_PUSH2(x29,x30)
        CFI_DEC_SP(512)
        mov     x26, x0
        mov     x27, x1
        mov     x28, x2
        add     x0, sp, #0
        add     x1, x27, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sqr_p521)
        add     x0, sp, #72
        add     x1, x27, #144
        add     x2, x28, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)
        add     x0, sp, #144
        add     x1, sp, #0
        add     x2, x28, #0
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)
        add     x0, sp, #72
        add     x1, sp, #0
        add     x2, sp, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)
        add     x0, sp, #360
        add     x1, sp, #144
        add     x2, x27, #0
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)
        add     x0, sp, #72
        add     x1, sp, #72
        add     x2, x27, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)
        add     x0, sp, #216
        add     x1, sp, #360
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sqr_p521)
        add     x0, sp, #0
        add     x1, sp, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sqr_p521)
        add     x0, sp, #288
        add     x1, sp, #216
        add     x2, x27, #0
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)
        add     x0, sp, #144
        add     x1, sp, #216
        add     x2, sp, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)
        add     x0, sp, #0
        add     x1, sp, #0
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)
        add     x0, sp, #216
        add     x1, sp, #144
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)
        add     x0, sp, #360
        add     x1, sp, #360
        add     x2, x27, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)
        add     x0, sp, #0
        add     x1, sp, #0
        add     x2, sp, #144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)
        add     x0, sp, #288
        add     x1, sp, #288
        add     x2, sp, #0
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)
        add     x0, sp, #216
        add     x1, sp, #216
        add     x2, x27, #72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)
        add     x0, sp, #288
        add     x1, sp, #72
        add     x2, sp, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)
        add     x0, sp, #288
        add     x1, sp, #288
        add     x2, sp, #216
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)
        ldp     x0, x1, [x27, #144]
        orr     x0, x0, x1
        ldp     x2, x3, [x27, #160]
        orr     x2, x2, x3
        ldp     x4, x5, [x27, #176]
        orr     x4, x4, x5
        ldp     x6, x7, [x27, #192]
        orr     x6, x6, x7
        ldr     x8, [x27, #208]
        orr     x0, x0, x2
        orr     x4, x4, x6
        orr     x0, x0, x4
        orr     x0, x0, x8
        cmp     x0, xzr
        ldp     x0, x1, [sp, #0]
        ldp     x20, x21, [x28, #0]
        csel    x0, x0, x20, ne
        csel    x1, x1, x21, ne
        ldp     x2, x3, [sp, #16]
        ldp     x20, x21, [x28, #16]
        csel    x2, x2, x20, ne
        csel    x3, x3, x21, ne
        ldp     x4, x5, [sp, #32]
        ldp     x20, x21, [x28, #32]
        csel    x4, x4, x20, ne
        csel    x5, x5, x21, ne
        ldp     x6, x7, [sp, #48]
        ldp     x20, x21, [x28, #48]
        csel    x6, x6, x20, ne
        csel    x7, x7, x21, ne
        ldr     x8, [sp, #64]
        ldr     x20, [x28, #64]
        csel    x8, x8, x20, ne
        ldp     x10, x11, [sp, #288]
        ldp     x20, x21, [x28, #72]
        csel    x10, x10, x20, ne
        csel    x11, x11, x21, ne
        ldp     x12, x13, [sp, #304]
        ldp     x20, x21, [x28, #88]
        csel    x12, x12, x20, ne
        csel    x13, x13, x21, ne
        ldp     x14, x15, [sp, #320]
        ldp     x20, x21, [x28, #104]
        csel    x14, x14, x20, ne
        csel    x15, x15, x21, ne
        ldp     x16, x17, [sp, #336]
        ldp     x20, x21, [x28, #120]
        csel    x16, x16, x20, ne
        csel    x17, x17, x21, ne
        ldr     x19, [sp, #352]
        ldr     x20, [x28, #136]
        csel    x19, x19, x20, ne
        stp     x0, x1, [x26, #0]
        stp     x2, x3, [x26, #16]
        stp     x4, x5, [x26, #32]
        stp     x6, x7, [x26, #48]
        str     x8, [x26, #64]
        stp     x10, x11, [x26, #72]
        stp     x12, x13, [x26, #88]
        stp     x14, x15, [x26, #104]
        stp     x16, x17, [x26, #120]
        str     x19, [x26, #136]
        ldp     x0, x1, [sp, #360]
        mov     x20, #1
        csel    x0, x0, x20, ne
        csel    x1, x1, xzr, ne
        ldp     x2, x3, [sp, #376]
        csel    x2, x2, xzr, ne
        csel    x3, x3, xzr, ne
        ldp     x4, x5, [sp, #392]
        csel    x4, x4, xzr, ne
        csel    x5, x5, xzr, ne
        ldp     x6, x7, [sp, #408]
        csel    x6, x6, xzr, ne
        csel    x7, x7, xzr, ne
        ldr     x8, [sp, #424]
        csel    x8, x8, xzr, ne
        stp     x0, x1, [x26, #144]
        stp     x2, x3, [x26, #160]
        stp     x4, x5, [x26, #176]
        stp     x6, x7, [x26, #192]
        str     x8, [x26, #208]
        CFI_INC_SP(512)
        CFI_POP2(x29,x30)
        CFI_POP2(x27,x28)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521:
        CFI_START
        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x2]
        ldp     x9, x10, [x2, #16]
        mul     x11, x3, x7
        mul     x15, x4, x8
        mul     x16, x5, x9
        mul     x17, x6, x10
        umulh   x19, x3, x7
        adds    x15, x15, x19
        umulh   x19, x4, x8
        adcs    x16, x16, x19
        umulh   x19, x5, x9
        adcs    x17, x17, x19
        umulh   x19, x6, x10
        adc     x19, x19, xzr
        adds    x12, x15, x11
        adcs    x15, x16, x15
        adcs    x16, x17, x16
        adcs    x17, x19, x17
        adc     x19, xzr, x19
        adds    x13, x15, x11
        adcs    x14, x16, x12
        adcs    x15, x17, x15
        adcs    x16, x19, x16
        adcs    x17, xzr, x17
        adc     x19, xzr, x19
        subs    x24, x5, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x16, x16, x23
        eor     x22, x22, x21
        adcs    x17, x17, x22
        adc     x19, x19, x21
        subs    x24, x3, x4
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x8, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x12, x12, x23
        eor     x22, x22, x21
        adcs    x13, x13, x22
        adcs    x14, x14, x21
        adcs    x15, x15, x21
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x4, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x8
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x15, x15, x23
        eor     x22, x22, x21
        adcs    x16, x16, x22
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x3, x5
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x9, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x13, x13, x23
        eor     x22, x22, x21
        adcs    x14, x14, x22
        adcs    x15, x15, x21
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x3, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x14, x14, x23
        eor     x22, x22, x21
        adcs    x15, x15, x22
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x4, x5
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x9, x8
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x14, x14, x23
        eor     x22, x22, x21
        adcs    x15, x15, x22
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        lsl     x21, x11, #9
        extr    x11, x12, x11, #55
        extr    x12, x13, x12, #55
        extr    x13, x14, x13, #55
        lsr     x14, x14, #55
        ldp     x3, x4, [x1, #32]
        ldp     x5, x6, [x1, #48]
        ldp     x7, x8, [x2, #32]
        ldp     x9, x10, [x2, #48]
        stp     x15, x16, [sp, #432]
        stp     x17, x19, [sp, #448]
        stp     x21, x11, [sp, #464]
        stp     x12, x13, [sp, #480]
        str     x14, [sp, #496]
        mul     x11, x3, x7
        mul     x15, x4, x8
        mul     x16, x5, x9
        mul     x17, x6, x10
        umulh   x19, x3, x7
        adds    x15, x15, x19
        umulh   x19, x4, x8
        adcs    x16, x16, x19
        umulh   x19, x5, x9
        adcs    x17, x17, x19
        umulh   x19, x6, x10
        adc     x19, x19, xzr
        adds    x12, x15, x11
        adcs    x15, x16, x15
        adcs    x16, x17, x16
        adcs    x17, x19, x17
        adc     x19, xzr, x19
        adds    x13, x15, x11
        adcs    x14, x16, x12
        adcs    x15, x17, x15
        adcs    x16, x19, x16
        adcs    x17, xzr, x17
        adc     x19, xzr, x19
        subs    x24, x5, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x16, x16, x23
        eor     x22, x22, x21
        adcs    x17, x17, x22
        adc     x19, x19, x21
        subs    x24, x3, x4
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x8, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x12, x12, x23
        eor     x22, x22, x21
        adcs    x13, x13, x22
        adcs    x14, x14, x21
        adcs    x15, x15, x21
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x4, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x8
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x15, x15, x23
        eor     x22, x22, x21
        adcs    x16, x16, x22
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x3, x5
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x9, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x13, x13, x23
        eor     x22, x22, x21
        adcs    x14, x14, x22
        adcs    x15, x15, x21
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x3, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x14, x14, x23
        eor     x22, x22, x21
        adcs    x15, x15, x22
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x4, x5
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x9, x8
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x14, x14, x23
        eor     x22, x22, x21
        adcs    x15, x15, x22
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        ldp     x23, x22, [sp, #432]
        adds    x11, x11, x23
        adcs    x12, x12, x22
        stp     x11, x12, [sp, #432]
        ldp     x23, x22, [sp, #448]
        adcs    x13, x13, x23
        adcs    x14, x14, x22
        stp     x13, x14, [sp, #448]
        ldp     x23, x22, [sp, #464]
        adcs    x15, x15, x23
        adcs    x16, x16, x22
        stp     x15, x16, [sp, #464]
        ldp     x23, x22, [sp, #480]
        adcs    x17, x17, x23
        adcs    x19, x19, x22
        stp     x17, x19, [sp, #480]
        ldr     x21, [sp, #496]
        adc     x21, x21, xzr
        str     x21, [sp, #496]
        ldp     x23, x22, [x1]
        subs    x3, x3, x23
        sbcs    x4, x4, x22
        ldp     x23, x22, [x1, #16]
        sbcs    x5, x5, x23
        sbcs    x6, x6, x22
        csetm   x24, lo
        ldp     x23, x22, [x2]
        subs    x7, x23, x7
        sbcs    x8, x22, x8
        ldp     x23, x22, [x2, #16]
        sbcs    x9, x23, x9
        sbcs    x10, x22, x10
        csetm   x25, lo
        eor     x3, x3, x24
        subs    x3, x3, x24
        eor     x4, x4, x24
        sbcs    x4, x4, x24
        eor     x5, x5, x24
        sbcs    x5, x5, x24
        eor     x6, x6, x24
        sbc     x6, x6, x24
        eor     x7, x7, x25
        subs    x7, x7, x25
        eor     x8, x8, x25
        sbcs    x8, x8, x25
        eor     x9, x9, x25
        sbcs    x9, x9, x25
        eor     x10, x10, x25
        sbc     x10, x10, x25
        eor     x25, x25, x24
        mul     x11, x3, x7
        mul     x15, x4, x8
        mul     x16, x5, x9
        mul     x17, x6, x10
        umulh   x19, x3, x7
        adds    x15, x15, x19
        umulh   x19, x4, x8
        adcs    x16, x16, x19
        umulh   x19, x5, x9
        adcs    x17, x17, x19
        umulh   x19, x6, x10
        adc     x19, x19, xzr
        adds    x12, x15, x11
        adcs    x15, x16, x15
        adcs    x16, x17, x16
        adcs    x17, x19, x17
        adc     x19, xzr, x19
        adds    x13, x15, x11
        adcs    x14, x16, x12
        adcs    x15, x17, x15
        adcs    x16, x19, x16
        adcs    x17, xzr, x17
        adc     x19, xzr, x19
        subs    x24, x5, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x9
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x16, x16, x23
        eor     x22, x22, x21
        adcs    x17, x17, x22
        adc     x19, x19, x21
        subs    x24, x3, x4
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x8, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x12, x12, x23
        eor     x22, x22, x21
        adcs    x13, x13, x22
        adcs    x14, x14, x21
        adcs    x15, x15, x21
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x4, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x8
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x15, x15, x23
        eor     x22, x22, x21
        adcs    x16, x16, x22
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x3, x5
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x9, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x13, x13, x23
        eor     x22, x22, x21
        adcs    x14, x14, x22
        adcs    x15, x15, x21
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x3, x6
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x10, x7
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x14, x14, x23
        eor     x22, x22, x21
        adcs    x15, x15, x22
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        subs    x24, x4, x5
        cneg    x24, x24, lo
        csetm   x21, lo
        subs    x22, x9, x8
        cneg    x22, x22, lo
        mul     x23, x24, x22
        umulh   x22, x24, x22
        cinv    x21, x21, lo
        cmn     x21, #1
        eor     x23, x23, x21
        adcs    x14, x14, x23
        eor     x22, x22, x21
        adcs    x15, x15, x22
        adcs    x16, x16, x21
        adcs    x17, x17, x21
        adc     x19, x19, x21
        ldp     x3, x4, [sp, #432]
        ldp     x5, x6, [sp, #448]
        eor     x11, x11, x25
        adds    x11, x11, x3
        eor     x12, x12, x25
        adcs    x12, x12, x4
        eor     x13, x13, x25
        adcs    x13, x13, x5
        eor     x14, x14, x25
        adcs    x14, x14, x6
        eor     x15, x15, x25
        ldp     x7, x8, [sp, #464]
        ldp     x9, x10, [sp, #480]
        ldr     x20, [sp, #496]
        adcs    x15, x15, x7
        eor     x16, x16, x25
        adcs    x16, x16, x8
        eor     x17, x17, x25
        adcs    x17, x17, x9
        eor     x19, x19, x25
        adcs    x19, x19, x10
        adc     x21, x20, xzr
        adds    x15, x15, x3
        adcs    x16, x16, x4
        adcs    x17, x17, x5
        adcs    x19, x19, x6
        and     x25, x25, #0x1ff
        lsl     x24, x11, #9
        orr     x24, x24, x25
        adcs    x7, x7, x24
        extr    x24, x12, x11, #55
        adcs    x8, x8, x24
        extr    x24, x13, x12, #55
        adcs    x9, x9, x24
        extr    x24, x14, x13, #55
        adcs    x10, x10, x24
        lsr     x24, x14, #55
        adc     x20, x24, x20
        ldr     x6, [x2, #64]
        ldp     x3, x4, [x1]
        and     x23, x3, #0xfffffffffffff
        mul     x23, x6, x23
        ldr     x14, [x1, #64]
        ldp     x11, x12, [x2]
        and     x24, x11, #0xfffffffffffff
        mul     x24, x14, x24
        add     x23, x23, x24
        extr    x24, x4, x3, #52
        and     x24, x24, #0xfffffffffffff
        mul     x22, x6, x24
        extr    x24, x12, x11, #52
        and     x24, x24, #0xfffffffffffff
        mul     x24, x14, x24
        add     x22, x22, x24
        lsr     x24, x23, #52
        add     x22, x22, x24
        lsl     x23, x23, #12
        extr    x24, x22, x23, #12
        adds    x15, x15, x24
        ldp     x5, x3, [x1, #16]
        ldp     x13, x11, [x2, #16]
        extr    x24, x5, x4, #40
        and     x24, x24, #0xfffffffffffff
        mul     x23, x6, x24
        extr    x24, x13, x12, #40
        and     x24, x24, #0xfffffffffffff
        mul     x24, x14, x24
        add     x23, x23, x24
        lsr     x24, x22, #52
        add     x23, x23, x24
        lsl     x22, x22, #12
        extr    x24, x23, x22, #24
        adcs    x16, x16, x24
        extr    x24, x3, x5, #28
        and     x24, x24, #0xfffffffffffff
        mul     x22, x6, x24
        extr    x24, x11, x13, #28
        and     x24, x24, #0xfffffffffffff
        mul     x24, x14, x24
        add     x22, x22, x24
        lsr     x24, x23, #52
        add     x22, x22, x24
        lsl     x23, x23, #12
        extr    x24, x22, x23, #36
        adcs    x17, x17, x24
        and     x25, x16, x17
        ldp     x4, x5, [x1, #32]
        ldp     x12, x13, [x2, #32]
        extr    x24, x4, x3, #16
        and     x24, x24, #0xfffffffffffff
        mul     x23, x6, x24
        extr    x24, x12, x11, #16
        and     x24, x24, #0xfffffffffffff
        mul     x24, x14, x24
        add     x23, x23, x24
        lsl     x21, x21, #48
        add     x23, x23, x21
        lsr     x24, x22, #52
        add     x23, x23, x24
        lsl     x22, x22, #12
        extr    x24, x23, x22, #48
        adcs    x19, x19, x24
        and     x25, x25, x19
        lsr     x24, x4, #4
        and     x24, x24, #0xfffffffffffff
        mul     x22, x6, x24
        lsr     x24, x12, #4
        and     x24, x24, #0xfffffffffffff
        mul     x24, x14, x24
        add     x22, x22, x24
        lsr     x24, x23, #52
        add     x22, x22, x24
        lsl     x23, x23, #12
        extr    x21, x22, x23, #60
        extr    x24, x5, x4, #56
        and     x24, x24, #0xfffffffffffff
        mul     x23, x6, x24
        extr    x24, x13, x12, #56
        and     x24, x24, #0xfffffffffffff
        mul     x24, x14, x24
        add     x23, x23, x24
        lsr     x24, x22, #52
        add     x23, x23, x24
        lsl     x21, x21, #8
        extr    x24, x23, x21, #8
        adcs    x7, x7, x24
        and     x25, x25, x7
        ldp     x3, x4, [x1, #48]
        ldp     x11, x12, [x2, #48]
        extr    x24, x3, x5, #44
        and     x24, x24, #0xfffffffffffff
        mul     x22, x6, x24
        extr    x24, x11, x13, #44
        and     x24, x24, #0xfffffffffffff
        mul     x24, x14, x24
        add     x22, x22, x24
        lsr     x24, x23, #52
        add     x22, x22, x24
        lsl     x23, x23, #12
        extr    x24, x22, x23, #20
        adcs    x8, x8, x24
        and     x25, x25, x8
        extr    x24, x4, x3, #32
        and     x24, x24, #0xfffffffffffff
        mul     x23, x6, x24
        extr    x24, x12, x11, #32
        and     x24, x24, #0xfffffffffffff
        mul     x24, x14, x24
        add     x23, x23, x24
        lsr     x24, x22, #52
        add     x23, x23, x24
        lsl     x22, x22, #12
        extr    x24, x23, x22, #32
        adcs    x9, x9, x24
        and     x25, x25, x9
        lsr     x24, x4, #20
        mul     x22, x6, x24
        lsr     x24, x12, #20
        mul     x24, x14, x24
        add     x22, x22, x24
        lsr     x24, x23, #52
        add     x22, x22, x24
        lsl     x23, x23, #12
        extr    x24, x22, x23, #44
        adcs    x10, x10, x24
        and     x25, x25, x10
        mul     x24, x6, x14
        lsr     x22, x22, #44
        add     x24, x24, x22
        adc     x20, x20, x24
        lsr     x22, x20, #9
        orr     x20, x20, #0xfffffffffffffe00
        cmp     xzr, xzr
        adcs    xzr, x15, x22
        adcs    xzr, x25, xzr
        adcs    xzr, x20, xzr
        adcs    x15, x15, x22
        adcs    x16, x16, xzr
        adcs    x17, x17, xzr
        adcs    x19, x19, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adc     x20, x20, xzr
        and     x22, x15, #0x1ff
        extr    x15, x16, x15, #9
        extr    x16, x17, x16, #9
        stp     x15, x16, [x0]
        extr    x17, x19, x17, #9
        extr    x19, x7, x19, #9
        stp     x17, x19, [x0, #16]
        extr    x7, x8, x7, #9
        extr    x8, x9, x8, #9
        stp     x7, x8, [x0, #32]
        extr    x9, x10, x9, #9
        extr    x10, x20, x10, #9
        stp     x9, x10, [x0, #48]
        str     x22, [x0, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_mul_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sqr_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sqr_p521:
        CFI_START
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        mul     x12, x6, x8
        mul     x17, x7, x9
        umulh   x22, x6, x8
        subs    x23, x6, x7
        cneg    x23, x23, cc
        csetm   x11, cc
        subs    x10, x9, x8
        cneg    x10, x10, cc
        mul     x16, x23, x10
        umulh   x10, x23, x10
        cinv    x11, x11, cc
        eor     x16, x16, x11
        eor     x10, x10, x11
        adds    x13, x12, x22
        adc     x22, x22, xzr
        umulh   x23, x7, x9
        adds    x13, x13, x17
        adcs    x22, x22, x23
        adc     x23, x23, xzr
        adds    x22, x22, x17
        adc     x23, x23, xzr
        cmn     x11, #0x1
        adcs    x13, x13, x16
        adcs    x22, x22, x10
        adc     x23, x23, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adcs    x22, x22, x22
        adcs    x23, x23, x23
        adc     x19, xzr, xzr
        mul     x10, x6, x6
        mul     x16, x7, x7
        mul     x21, x6, x7
        umulh   x11, x6, x6
        umulh   x17, x7, x7
        umulh   x20, x6, x7
        adds    x11, x11, x21
        adcs    x16, x16, x20
        adc     x17, x17, xzr
        adds    x11, x11, x21
        adcs    x16, x16, x20
        adc     x17, x17, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x22, x22, xzr
        adcs    x23, x23, xzr
        adc     x19, x19, xzr
        mul     x14, x8, x8
        mul     x16, x9, x9
        mul     x21, x8, x9
        umulh   x15, x8, x8
        umulh   x17, x9, x9
        umulh   x20, x8, x9
        adds    x15, x15, x21
        adcs    x16, x16, x20
        adc     x17, x17, xzr
        adds    x15, x15, x21
        adcs    x16, x16, x20
        adc     x17, x17, xzr
        adds    x14, x14, x22
        adcs    x15, x15, x23
        adcs    x16, x16, x19
        adc     x17, x17, xzr
        ldr     x19, [x1, #64]
        add     x23, x19, x19
        mul     x19, x19, x19
        and     x21, x2, #0xfffffffffffff
        mul     x21, x23, x21
        extr    x20, x3, x2, #52
        and     x20, x20, #0xfffffffffffff
        mul     x20, x23, x20
        lsr     x22, x21, #52
        add     x20, x20, x22
        lsl     x21, x21, #12
        extr    x22, x20, x21, #12
        adds    x10, x10, x22
        extr    x21, x4, x3, #40
        and     x21, x21, #0xfffffffffffff
        mul     x21, x23, x21
        lsr     x22, x20, #52
        add     x21, x21, x22
        lsl     x20, x20, #12
        extr    x22, x21, x20, #24
        adcs    x11, x11, x22
        extr    x20, x5, x4, #28
        and     x20, x20, #0xfffffffffffff
        mul     x20, x23, x20
        lsr     x22, x21, #52
        add     x20, x20, x22
        lsl     x21, x21, #12
        extr    x22, x20, x21, #36
        adcs    x12, x12, x22
        extr    x21, x6, x5, #16
        and     x21, x21, #0xfffffffffffff
        mul     x21, x23, x21
        lsr     x22, x20, #52
        add     x21, x21, x22
        lsl     x20, x20, #12
        extr    x22, x21, x20, #48
        adcs    x13, x13, x22
        lsr     x20, x6, #4
        and     x20, x20, #0xfffffffffffff
        mul     x20, x23, x20
        lsr     x22, x21, #52
        add     x20, x20, x22
        lsl     x21, x21, #12
        extr    x24, x20, x21, #60
        extr    x21, x7, x6, #56
        and     x21, x21, #0xfffffffffffff
        mul     x21, x23, x21
        lsr     x22, x20, #52
        add     x21, x21, x22
        lsl     x24, x24, #8
        extr    x22, x21, x24, #8
        adcs    x14, x14, x22
        extr    x20, x8, x7, #44
        and     x20, x20, #0xfffffffffffff
        mul     x20, x23, x20
        lsr     x22, x21, #52
        add     x20, x20, x22
        lsl     x21, x21, #12
        extr    x22, x20, x21, #20
        adcs    x15, x15, x22
        extr    x21, x9, x8, #32
        and     x21, x21, #0xfffffffffffff
        mul     x21, x23, x21
        lsr     x22, x20, #52
        add     x21, x21, x22
        lsl     x20, x20, #12
        extr    x22, x21, x20, #32
        adcs    x16, x16, x22
        lsr     x20, x9, #20
        mul     x20, x23, x20
        lsr     x22, x21, #52
        add     x20, x20, x22
        lsl     x21, x21, #12
        extr    x22, x20, x21, #44
        adcs    x17, x17, x22
        lsr     x20, x20, #44
        adc     x19, x19, x20
        extr    x21, x11, x10, #9
        extr    x20, x12, x11, #9
        stp     x21, x20, [x0]
        extr    x21, x13, x12, #9
        extr    x20, x14, x13, #9
        stp     x21, x20, [x0, #16]
        extr    x21, x15, x14, #9
        extr    x20, x16, x15, #9
        stp     x21, x20, [x0, #32]
        extr    x21, x17, x16, #9
        extr    x20, x19, x17, #9
        stp     x21, x20, [x0, #48]
        and     x22, x10, #0x1ff
        lsr     x19, x19, #9
        add     x22, x22, x19
        str     x22, [x0, #64]
        mul     x12, x2, x4
        mul     x17, x3, x5
        umulh   x22, x2, x4
        subs    x23, x2, x3
        cneg    x23, x23, cc
        csetm   x11, cc
        subs    x10, x5, x4
        cneg    x10, x10, cc
        mul     x16, x23, x10
        umulh   x10, x23, x10
        cinv    x11, x11, cc
        eor     x16, x16, x11
        eor     x10, x10, x11
        adds    x13, x12, x22
        adc     x22, x22, xzr
        umulh   x23, x3, x5
        adds    x13, x13, x17
        adcs    x22, x22, x23
        adc     x23, x23, xzr
        adds    x22, x22, x17
        adc     x23, x23, xzr
        cmn     x11, #0x1
        adcs    x13, x13, x16
        adcs    x22, x22, x10
        adc     x23, x23, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adcs    x22, x22, x22
        adcs    x23, x23, x23
        adc     x19, xzr, xzr
        mul     x10, x2, x2
        mul     x16, x3, x3
        mul     x21, x2, x3
        umulh   x11, x2, x2
        umulh   x17, x3, x3
        umulh   x20, x2, x3
        adds    x11, x11, x21
        adcs    x16, x16, x20
        adc     x17, x17, xzr
        adds    x11, x11, x21
        adcs    x16, x16, x20
        adc     x17, x17, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x22, x22, xzr
        adcs    x23, x23, xzr
        adc     x19, x19, xzr
        mul     x14, x4, x4
        mul     x16, x5, x5
        mul     x21, x4, x5
        umulh   x15, x4, x4
        umulh   x17, x5, x5
        umulh   x20, x4, x5
        adds    x15, x15, x21
        adcs    x16, x16, x20
        adc     x17, x17, xzr
        adds    x15, x15, x21
        adcs    x16, x16, x20
        adc     x17, x17, xzr
        adds    x14, x14, x22
        adcs    x15, x15, x23
        adcs    x16, x16, x19
        adc     x17, x17, xzr
        ldp     x21, x20, [x0]
        adds    x21, x21, x10
        adcs    x20, x20, x11
        stp     x21, x20, [x0]
        ldp     x21, x20, [x0, #16]
        adcs    x21, x21, x12
        adcs    x20, x20, x13
        stp     x21, x20, [x0, #16]
        ldp     x21, x20, [x0, #32]
        adcs    x21, x21, x14
        adcs    x20, x20, x15
        stp     x21, x20, [x0, #32]
        ldp     x21, x20, [x0, #48]
        adcs    x21, x21, x16
        adcs    x20, x20, x17
        stp     x21, x20, [x0, #48]
        ldr     x22, [x0, #64]
        adc     x22, x22, xzr
        str     x22, [x0, #64]
        mul     x10, x2, x6
        mul     x14, x3, x7
        mul     x15, x4, x8
        mul     x16, x5, x9
        umulh   x17, x2, x6
        adds    x14, x14, x17
        umulh   x17, x3, x7
        adcs    x15, x15, x17
        umulh   x17, x4, x8
        adcs    x16, x16, x17
        umulh   x17, x5, x9
        adc     x17, x17, xzr
        adds    x11, x14, x10
        adcs    x14, x15, x14
        adcs    x15, x16, x15
        adcs    x16, x17, x16
        adc     x17, xzr, x17
        adds    x12, x14, x10
        adcs    x13, x15, x11
        adcs    x14, x16, x14
        adcs    x15, x17, x15
        adcs    x16, xzr, x16
        adc     x17, xzr, x17
        subs    x22, x4, x5
        cneg    x22, x22, cc
        csetm   x19, cc
        subs    x20, x9, x8
        cneg    x20, x20, cc
        mul     x21, x22, x20
        umulh   x20, x22, x20
        cinv    x19, x19, cc
        cmn     x19, #0x1
        eor     x21, x21, x19
        adcs    x15, x15, x21
        eor     x20, x20, x19
        adcs    x16, x16, x20
        adc     x17, x17, x19
        subs    x22, x2, x3
        cneg    x22, x22, cc
        csetm   x19, cc
        subs    x20, x7, x6
        cneg    x20, x20, cc
        mul     x21, x22, x20
        umulh   x20, x22, x20
        cinv    x19, x19, cc
        cmn     x19, #0x1
        eor     x21, x21, x19
        adcs    x11, x11, x21
        eor     x20, x20, x19
        adcs    x12, x12, x20
        adcs    x13, x13, x19
        adcs    x14, x14, x19
        adcs    x15, x15, x19
        adcs    x16, x16, x19
        adc     x17, x17, x19
        subs    x22, x3, x5
        cneg    x22, x22, cc
        csetm   x19, cc
        subs    x20, x9, x7
        cneg    x20, x20, cc
        mul     x21, x22, x20
        umulh   x20, x22, x20
        cinv    x19, x19, cc
        cmn     x19, #0x1
        eor     x21, x21, x19
        adcs    x14, x14, x21
        eor     x20, x20, x19
        adcs    x15, x15, x20
        adcs    x16, x16, x19
        adc     x17, x17, x19
        subs    x22, x2, x4
        cneg    x22, x22, cc
        csetm   x19, cc
        subs    x20, x8, x6
        cneg    x20, x20, cc
        mul     x21, x22, x20
        umulh   x20, x22, x20
        cinv    x19, x19, cc
        cmn     x19, #0x1
        eor     x21, x21, x19
        adcs    x12, x12, x21
        eor     x20, x20, x19
        adcs    x13, x13, x20
        adcs    x14, x14, x19
        adcs    x15, x15, x19
        adcs    x16, x16, x19
        adc     x17, x17, x19
        subs    x22, x2, x5
        cneg    x22, x22, cc
        csetm   x19, cc
        subs    x20, x9, x6
        cneg    x20, x20, cc
        mul     x21, x22, x20
        umulh   x20, x22, x20
        cinv    x19, x19, cc
        cmn     x19, #0x1
        eor     x21, x21, x19
        adcs    x13, x13, x21
        eor     x20, x20, x19
        adcs    x14, x14, x20
        adcs    x15, x15, x19
        adcs    x16, x16, x19
        adc     x17, x17, x19
        subs    x22, x3, x4
        cneg    x22, x22, cc
        csetm   x19, cc
        subs    x20, x8, x7
        cneg    x20, x20, cc
        mul     x21, x22, x20
        umulh   x20, x22, x20
        cinv    x19, x19, cc
        cmn     x19, #0x1
        eor     x21, x21, x19
        adcs    x13, x13, x21
        eor     x20, x20, x19
        adcs    x14, x14, x20
        adcs    x15, x15, x19
        adcs    x16, x16, x19
        adc     x17, x17, x19
        ldp     x21, x20, [x0]
        extr    x2, x15, x14, #8
        adds    x2, x2, x21
        extr    x3, x16, x15, #8
        adcs    x3, x3, x20
        ldp     x21, x20, [x0, #16]
        extr    x4, x17, x16, #8
        adcs    x4, x4, x21
        and     x22, x3, x4
        lsr     x5, x17, #8
        adcs    x5, x5, x20
        and     x22, x22, x5
        ldp     x21, x20, [x0, #32]
        lsl     x6, x10, #1
        adcs    x6, x6, x21
        and     x22, x22, x6
        extr    x7, x11, x10, #63
        adcs    x7, x7, x20
        and     x22, x22, x7
        ldp     x21, x20, [x0, #48]
        extr    x8, x12, x11, #63
        adcs    x8, x8, x21
        and     x22, x22, x8
        extr    x9, x13, x12, #63
        adcs    x9, x9, x20
        and     x22, x22, x9
        ldr     x21, [x0, #64]
        extr    x10, x14, x13, #63
        and     x10, x10, #0x1ff
        adc     x10, x21, x10
        lsr     x20, x10, #9
        orr     x10, x10, #0xfffffffffffffe00
        cmp     xzr, xzr
        adcs    xzr, x2, x20
        adcs    xzr, x22, xzr
        adcs    xzr, x10, xzr
        adcs    x2, x2, x20
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adc     x10, x10, xzr
        and     x10, x10, #0x1ff
        stp     x2, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x6, x7, [x0, #32]
        stp     x8, x9, [x0, #48]
        str     x10, [x0, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sqr_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521:
        CFI_START
        ldp     x5, x6, [x1]
        ldp     x4, x3, [x2]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x1, #16]
        ldp     x4, x3, [x2, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x1, #32]
        ldp     x4, x3, [x2, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        ldp     x11, x12, [x1, #48]
        ldp     x4, x3, [x2, #48]
        sbcs    x11, x11, x4
        sbcs    x12, x12, x3
        ldr     x13, [x1, #64]
        ldr     x4, [x2, #64]
        sbcs    x13, x13, x4
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbcs    x10, x10, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        and     x13, x13, #0x1ff
        stp     x5, x6, [x0]
        stp     x7, x8, [x0, #16]
        stp     x9, x10, [x0, #32]
        stp     x11, x12, [x0, #48]
        str     x13, [x0, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_p521_jmixadd_local_sub_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_DEC_SP(80)
        ldr     q6, [x2]
        ldp     x10, x17, [x1, #16]
        ldr     q4, [x1]
        ldr     q16, [x2, #32]
        ldp     x5, x20, [x2, #16]
        ldr     q2, [x1, #32]
        movi    v31.2D, #0x00000000ffffffff
        uzp2    v17.4S, v6.4S, v6.4S
        rev64   v7.4S, v6.4S
        ldp     x15, x21, [x1]
        xtn     v25.2S, v6.2D
        xtn     v22.2S, v4.2D
        subs    x14, x10, x17
        mul     v7.4S, v7.4S, v4.4S
        csetm   x8, cc
        rev64   v3.4S, v16.4S
        xtn     v1.2S, v16.2D
        ldp     x13, x16, [x2]
        mul     x26, x10, x5
        uzp2    v16.4S, v16.4S, v16.4S
        uaddlp  v26.2D, v7.4S
        cneg    x4, x14, cc
        subs    x24, x15, x21
        xtn     v5.2S, v2.2D
        mul     v28.4S, v3.4S, v2.4S
        shl     v26.2D, v26.2D, #32
        mul     x22, x17, x20
        umull   v20.2D, v22.2S, v25.2S
        uzp2    v6.4S, v4.4S, v4.4S
        umull   v18.2D, v22.2S, v17.2S
        uzp2    v4.4S, v2.4S, v2.4S
        cneg    x14, x24, cc
        csetm   x7, cc
        umulh   x11, x17, x20
        usra    v18.2D, v20.2D, #32
        uaddlp  v7.2D, v28.4S
        subs    x19, x16, x13
        umlal   v26.2D, v22.2S, v25.2S
        cneg    x19, x19, cc
        shl     v28.2D, v7.2D, #32
        umull   v7.2D, v5.2S, v1.2S
        umull   v30.2D, v5.2S, v16.2S
        cinv    x6, x7, cc
        mul     x25, x14, x19
        umlal   v28.2D, v5.2S, v1.2S
        umull   v21.2D, v6.2S, v17.2S
        umulh   x14, x14, x19
        usra    v30.2D, v7.2D, #32
        subs    x9, x20, x5
        and     v29.16B, v18.16B, v31.16B
        cinv    x23, x8, cc
        mov     x8, v26.d[1]
        cneg    x12, x9, cc
        usra    v21.2D, v18.2D, #32
        umlal   v29.2D, v6.2S, v25.2S
        mul     x24, x4, x12
        umull   v18.2D, v4.2S, v16.2S
        movi    v25.2D, #0x00000000ffffffff
        eor     x9, x14, x6
        and     v7.16B, v30.16B, v25.16B
        usra    v21.2D, v29.2D, #32
        umulh   x7, x10, x5
        usra    v18.2D, v30.2D, #32
        umlal   v7.2D, v4.2S, v1.2S
        mov     x19, v21.d[0]
        umulh   x3, x4, x12
        mov     x14, v21.d[1]
        usra    v18.2D, v7.2D, #32
        adds    x4, x8, x19
        mov     x8, v26.d[0]
        adcs    x19, x26, x14
        adcs    x14, x22, x7
        adc     x12, x11, xzr
        adds    x11, x4, x8
        adcs    x26, x19, x4
        adcs    x22, x14, x19
        eor     x4, x24, x23
        adcs    x14, x12, x14
        eor     x7, x25, x6
        adc     x25, xzr, x12
        eor     x19, x3, x23
        adds    x3, x26, x8
        adcs    x24, x22, x11
        adcs    x12, x14, x26
        adcs    x22, x25, x22
        adcs    x26, xzr, x14
        adc     x14, xzr, x25
        cmn     x23, #0x1
        adcs    x22, x22, x4
        adcs    x19, x26, x19
        adc     x25, x14, x23
        subs    x14, x21, x17
        cneg    x23, x14, cc
        csetm   x26, cc
        subs    x4, x20, x16
        cneg    x14, x4, cc
        cinv    x4, x26, cc
        cmn     x6, #0x1
        adcs    x11, x11, x7
        mul     x7, x23, x14
        adcs    x9, x3, x9
        adcs    x26, x24, x6
        umulh   x3, x23, x14
        adcs    x14, x12, x6
        adcs    x22, x22, x6
        adcs    x12, x19, x6
        extr    x24, x11, x8, #55
        adc     x6, x25, x6
        subs    x19, x15, x17
        csetm   x17, cc
        cneg    x23, x19, cc
        subs    x19, x20, x13
        lsl     x25, x8, #9
        eor     x8, x7, x4
        cneg    x20, x19, cc
        umulh   x7, x23, x20
        cinv    x19, x17, cc
        subs    x17, x15, x10
        csetm   x15, cc
        stp     x25, x24, [sp, #32]
        cneg    x24, x17, cc
        mul     x20, x23, x20
        subs    x25, x5, x13
        cneg    x13, x25, cc
        cinv    x15, x15, cc
        mul     x25, x24, x13
        subs    x21, x21, x10
        csetm   x23, cc
        cneg    x17, x21, cc
        subs    x21, x5, x16
        umulh   x13, x24, x13
        cinv    x10, x23, cc
        cneg    x23, x21, cc
        cmn     x4, #0x1
        adcs    x14, x14, x8
        eor     x21, x3, x4
        adcs    x21, x22, x21
        eor     x5, x20, x19
        adcs    x24, x12, x4
        mul     x12, x17, x23
        eor     x8, x25, x15
        adc     x25, x6, x4
        cmn     x15, #0x1
        adcs    x6, x9, x8
        ldp     x20, x8, [x2, #48]
        eor     x9, x13, x15
        adcs    x4, x26, x9
        umulh   x26, x17, x23
        ldp     x17, x13, [x1, #48]
        adcs    x9, x14, x15
        adcs    x16, x21, x15
        adcs    x14, x24, x15
        eor     x21, x7, x19
        mul     x23, x17, x20
        adc     x24, x25, x15
        cmn     x19, #0x1
        adcs    x7, x4, x5
        adcs    x9, x9, x21
        umulh   x3, x13, x8
        adcs    x16, x16, x19
        adcs    x22, x14, x19
        eor     x5, x12, x10
        adc     x12, x24, x19
        cmn     x10, #0x1
        adcs    x19, x7, x5
        eor     x14, x26, x10
        mov     x7, v28.d[1]
        adcs    x24, x9, x14
        extr    x4, x19, x6, #55
        umulh   x15, x17, x20
        mov     x14, v18.d[1]
        lsr     x9, x19, #55
        adcs    x5, x16, x10
        mov     x16, v18.d[0]
        adcs    x19, x22, x10
        str     x9, [sp, #64]
        extr    x25, x6, x11, #55
        adc     x21, x12, x10
        subs    x26, x17, x13
        stp     x25, x4, [sp, #48]
        stp     x19, x21, [sp, #16]
        csetm   x6, cc
        cneg    x4, x26, cc
        mul     x19, x13, x8
        subs    x11, x8, x20
        stp     x24, x5, [sp]
        ldp     x21, x10, [x1, #32]
        cinv    x12, x6, cc
        cneg    x6, x11, cc
        mov     x9, v28.d[0]
        umulh   x25, x4, x6
        adds    x22, x7, x16
        ldp     x16, x5, [x2, #32]
        adcs    x14, x23, x14
        adcs    x11, x19, x15
        adc     x24, x3, xzr
        adds    x3, x22, x9
        adcs    x15, x14, x22
        mul     x22, x4, x6
        adcs    x6, x11, x14
        adcs    x4, x24, x11
        eor     x14, x25, x12
        adc     x26, xzr, x24
        subs    x7, x21, x10
        csetm   x23, cc
        cneg    x19, x7, cc
        subs    x24, x5, x16
        cneg    x11, x24, cc
        cinv    x7, x23, cc
        adds    x25, x15, x9
        eor     x23, x22, x12
        adcs    x22, x6, x3
        mul     x24, x19, x11
        adcs    x15, x4, x15
        adcs    x6, x26, x6
        umulh   x19, x19, x11
        adcs    x11, xzr, x4
        adc     x26, xzr, x26
        cmn     x12, #0x1
        adcs    x4, x6, x23
        eor     x6, x24, x7
        adcs    x14, x11, x14
        adc     x26, x26, x12
        subs    x11, x10, x13
        cneg    x12, x11, cc
        csetm   x11, cc
        eor     x19, x19, x7
        subs    x24, x8, x5
        cinv    x11, x11, cc
        cneg    x24, x24, cc
        cmn     x7, #0x1
        adcs    x3, x3, x6
        mul     x23, x12, x24
        adcs    x25, x25, x19
        adcs    x6, x22, x7
        umulh   x19, x12, x24
        adcs    x22, x15, x7
        adcs    x12, x4, x7
        eor     x24, x23, x11
        adcs    x4, x14, x7
        adc     x26, x26, x7
        eor     x19, x19, x11
        subs    x14, x21, x17
        cneg    x7, x14, cc
        csetm   x14, cc
        subs    x23, x20, x16
        cinv    x14, x14, cc
        cneg    x23, x23, cc
        cmn     x11, #0x1
        adcs    x22, x22, x24
        mul     x24, x7, x23
        adcs    x15, x12, x19
        adcs    x4, x4, x11
        adc     x19, x26, x11
        umulh   x26, x7, x23
        subs    x7, x21, x13
        eor     x11, x24, x14
        cneg    x23, x7, cc
        csetm   x12, cc
        subs    x7, x8, x16
        cneg    x7, x7, cc
        cinv    x12, x12, cc
        cmn     x14, #0x1
        eor     x26, x26, x14
        adcs    x11, x25, x11
        mul     x25, x23, x7
        adcs    x26, x6, x26
        adcs    x6, x22, x14
        adcs    x24, x15, x14
        umulh   x23, x23, x7
        adcs    x4, x4, x14
        adc     x22, x19, x14
        eor     x14, x25, x12
        eor     x7, x23, x12
        cmn     x12, #0x1
        adcs    x14, x26, x14
        ldp     x19, x25, [x2]
        ldp     x15, x23, [x2, #16]
        adcs    x26, x6, x7
        adcs    x24, x24, x12
        adcs    x7, x4, x12
        adc     x4, x22, x12
        subs    x19, x19, x16
        ldp     x16, x22, [x1]
        sbcs    x6, x25, x5
        ldp     x12, x25, [x1, #16]
        sbcs    x15, x15, x20
        sbcs    x8, x23, x8
        csetm   x23, cc
        subs    x21, x21, x16
        eor     x16, x19, x23
        sbcs    x19, x10, x22
        eor     x22, x6, x23
        eor     x8, x8, x23
        sbcs    x6, x17, x12
        sbcs    x13, x13, x25
        csetm   x12, cc
        subs    x10, x10, x17
        cneg    x17, x10, cc
        csetm   x25, cc
        subs    x5, x20, x5
        eor     x10, x19, x12
        cneg    x19, x5, cc
        eor     x20, x15, x23
        eor     x21, x21, x12
        cinv    x15, x25, cc
        mul     x25, x17, x19
        subs    x16, x16, x23
        sbcs    x5, x22, x23
        eor     x6, x6, x12
        sbcs    x20, x20, x23
        eor     x22, x13, x12
        sbc     x8, x8, x23
        subs    x21, x21, x12
        umulh   x19, x17, x19
        sbcs    x10, x10, x12
        sbcs    x17, x6, x12
        eor     x6, x19, x15
        eor     x19, x25, x15
        umulh   x25, x17, x20
        sbc     x13, x22, x12
        cmn     x15, #0x1
        adcs    x22, x14, x19
        adcs    x19, x26, x6
        ldp     x6, x26, [sp]
        adcs    x14, x24, x15
        umulh   x24, x21, x16
        adcs    x7, x7, x15
        adc     x15, x4, x15
        adds    x4, x9, x6
        eor     x9, x23, x12
        adcs    x12, x3, x26
        stp     x4, x12, [sp]
        ldp     x4, x26, [sp, #16]
        umulh   x12, x10, x5
        ldp     x6, x23, [sp, #32]
        adcs    x3, x11, x4
        mul     x4, x13, x8
        adcs    x26, x22, x26
        ldp     x22, x11, [sp, #48]
        adcs    x6, x19, x6
        stp     x3, x26, [sp, #16]
        mul     x26, x10, x5
        adcs    x14, x14, x23
        stp     x6, x14, [sp, #32]
        ldr     x6, [sp, #64]
        adcs    x22, x7, x22
        adcs    x14, x15, x11
        mul     x11, x17, x20
        adc     x19, x6, xzr
        stp     x22, x14, [sp, #48]
        adds    x14, x26, x24
        str     x19, [sp, #64]
        umulh   x19, x13, x8
        adcs    x7, x11, x12
        adcs    x22, x4, x25
        mul     x6, x21, x16
        adc     x19, x19, xzr
        subs    x11, x17, x13
        cneg    x12, x11, cc
        csetm   x11, cc
        subs    x24, x8, x20
        cinv    x11, x11, cc
        cneg    x24, x24, cc
        adds    x4, x14, x6
        adcs    x14, x7, x14
        mul     x3, x12, x24
        adcs    x7, x22, x7
        adcs    x22, x19, x22
        umulh   x12, x12, x24
        adc     x24, xzr, x19
        adds    x19, x14, x6
        eor     x3, x3, x11
        adcs    x26, x7, x4
        adcs    x14, x22, x14
        adcs    x25, x24, x7
        adcs    x23, xzr, x22
        eor     x7, x12, x11
        adc     x12, xzr, x24
        subs    x22, x21, x10
        cneg    x24, x22, cc
        csetm   x22, cc
        subs    x15, x5, x16
        cinv    x22, x22, cc
        cneg    x15, x15, cc
        cmn     x11, #0x1
        adcs    x3, x25, x3
        mul     x25, x24, x15
        adcs    x23, x23, x7
        adc     x11, x12, x11
        subs    x7, x10, x13
        umulh   x15, x24, x15
        cneg    x12, x7, cc
        csetm   x7, cc
        eor     x24, x25, x22
        eor     x25, x15, x22
        cmn     x22, #0x1
        adcs    x24, x4, x24
        adcs    x19, x19, x25
        adcs    x15, x26, x22
        adcs    x4, x14, x22
        adcs    x26, x3, x22
        adcs    x25, x23, x22
        adc     x23, x11, x22
        subs    x14, x21, x17
        cneg    x3, x14, cc
        csetm   x11, cc
        subs    x14, x8, x5
        cneg    x14, x14, cc
        cinv    x7, x7, cc
        subs    x13, x21, x13
        cneg    x21, x13, cc
        csetm   x13, cc
        mul     x22, x12, x14
        subs    x8, x8, x16
        cinv    x13, x13, cc
        umulh   x14, x12, x14
        cneg    x12, x8, cc
        subs    x8, x20, x16
        cneg    x8, x8, cc
        cinv    x16, x11, cc
        eor     x22, x22, x7
        cmn     x7, #0x1
        eor     x14, x14, x7
        adcs    x4, x4, x22
        mul     x11, x3, x8
        adcs    x22, x26, x14
        adcs    x14, x25, x7
        eor     x25, x24, x9
        adc     x26, x23, x7
        umulh   x7, x3, x8
        subs    x17, x10, x17
        cneg    x24, x17, cc
        eor     x3, x11, x16
        csetm   x11, cc
        subs    x20, x20, x5
        cneg    x5, x20, cc
        cinv    x11, x11, cc
        cmn     x16, #0x1
        mul     x17, x21, x12
        eor     x8, x7, x16
        adcs    x10, x19, x3
        and     x19, x9, #0x1ff
        adcs    x20, x15, x8
        umulh   x15, x21, x12
        eor     x12, x10, x9
        eor     x8, x6, x9
        adcs    x6, x4, x16
        adcs    x4, x22, x16
        adcs    x21, x14, x16
        adc     x7, x26, x16
        mul     x10, x24, x5
        cmn     x13, #0x1
        ldp     x3, x14, [x1]
        eor     x17, x17, x13
        umulh   x5, x24, x5
        adcs    x20, x20, x17
        eor     x17, x15, x13
        adcs    x16, x6, x17
        eor     x22, x10, x11
        adcs    x23, x4, x13
        extr    x10, x14, x3, #52
        and     x26, x3, #0xfffffffffffff
        adcs    x24, x21, x13
        and     x15, x10, #0xfffffffffffff
        adc     x6, x7, x13
        cmn     x11, #0x1
        adcs    x17, x20, x22
        eor     x4, x5, x11
        ldp     x21, x10, [sp]
        adcs    x7, x16, x4
        eor     x16, x17, x9
        eor     x13, x7, x9
        ldp     x3, x17, [sp, #16]
        adcs    x7, x23, x11
        eor     x23, x7, x9
        ldp     x5, x22, [sp, #32]
        adcs    x7, x24, x11
        adc     x24, x6, x11
        ldr     x6, [x2, #64]
        adds    x20, x8, x21
        lsl     x11, x20, #9
        eor     x4, x7, x9
        orr     x7, x11, x19
        eor     x8, x24, x9
        adcs    x11, x25, x10
        mul     x26, x6, x26
        ldp     x19, x24, [sp, #48]
        adcs    x12, x12, x3
        adcs    x16, x16, x17
        adcs    x9, x13, x5
        ldr     x25, [sp, #64]
        extr    x20, x11, x20, #55
        adcs    x13, x23, x22
        adcs    x4, x4, x19
        extr    x23, x12, x11, #55
        adcs    x8, x8, x24
        adc     x11, x25, xzr
        adds    x21, x9, x21
        extr    x9, x16, x12, #55
        lsr     x12, x16, #55
        adcs    x10, x13, x10
        mul     x15, x6, x15
        adcs    x13, x4, x3
        ldp     x16, x4, [x2]
        ldr     x3, [x1, #64]
        adcs    x17, x8, x17
        adcs    x5, x5, x7
        adcs    x20, x22, x20
        adcs    x8, x19, x23
        and     x22, x16, #0xfffffffffffff
        ldp     x19, x7, [x1, #16]
        adcs    x9, x24, x9
        extr    x24, x4, x16, #52
        adc     x16, x12, x25
        mul     x22, x3, x22
        and     x25, x24, #0xfffffffffffff
        extr    x14, x19, x14, #40
        and     x12, x14, #0xfffffffffffff
        extr    x23, x7, x19, #28
        ldp     x19, x24, [x2, #16]
        mul     x14, x3, x25
        and     x23, x23, #0xfffffffffffff
        add     x22, x26, x22
        lsl     x11, x11, #48
        lsr     x26, x22, #52
        lsl     x25, x22, #12
        mul     x22, x6, x12
        extr    x12, x19, x4, #40
        add     x4, x15, x14
        mul     x15, x6, x23
        add     x4, x4, x26
        extr    x23, x24, x19, #28
        ldp     x14, x19, [x1, #32]
        and     x26, x12, #0xfffffffffffff
        extr    x12, x4, x25, #12
        and     x25, x23, #0xfffffffffffff
        adds    x21, x21, x12
        mul     x12, x3, x26
        extr    x23, x14, x7, #16
        and     x23, x23, #0xfffffffffffff
        mul     x7, x3, x25
        ldp     x25, x26, [x2, #32]
        add     x12, x22, x12
        extr    x22, x19, x14, #56
        mul     x23, x6, x23
        lsr     x14, x14, #4
        extr    x24, x25, x24, #16
        add     x7, x15, x7
        and     x15, x24, #0xfffffffffffff
        and     x22, x22, #0xfffffffffffff
        lsr     x24, x4, #52
        mul     x15, x3, x15
        and     x14, x14, #0xfffffffffffff
        add     x12, x12, x24
        lsl     x24, x4, #12
        lsr     x4, x12, #52
        extr    x24, x12, x24, #24
        adcs    x10, x10, x24
        lsl     x24, x12, #12
        add     x12, x7, x4
        mul     x22, x6, x22
        add     x4, x23, x15
        extr    x7, x12, x24, #36
        adcs    x13, x13, x7
        lsl     x15, x12, #12
        add     x7, x4, x11
        lsr     x24, x12, #52
        ldp     x23, x11, [x2, #48]
        add     x4, x7, x24
        mul     x12, x6, x14
        extr    x7, x26, x25, #56
        extr    x14, x4, x15, #48
        and     x2, x7, #0xfffffffffffff
        extr    x24, x11, x23, #32
        ldp     x15, x7, [x1, #48]
        and     x1, x24, #0xfffffffffffff
        lsr     x24, x4, #52
        mul     x2, x3, x2
        extr    x26, x23, x26, #44
        lsr     x23, x25, #4
        and     x23, x23, #0xfffffffffffff
        and     x25, x26, #0xfffffffffffff
        extr    x26, x7, x15, #32
        extr    x19, x15, x19, #44
        mul     x23, x3, x23
        and     x15, x26, #0xfffffffffffff
        lsl     x26, x4, #12
        and     x4, x19, #0xfffffffffffff
        lsr     x11, x11, #20
        mul     x19, x6, x4
        adcs    x17, x17, x14
        add     x14, x22, x2
        add     x22, x12, x23
        lsr     x7, x7, #20
        add     x22, x22, x24
        extr    x2, x22, x26, #60
        mul     x24, x3, x25
        lsr     x22, x22, #52
        add     x14, x14, x22
        lsl     x22, x2, #8
        extr    x22, x14, x22, #8
        lsl     x2, x14, #12
        mul     x1, x3, x1
        adcs    x12, x5, x22
        mul     x5, x6, x15
        and     x26, x10, x13
        and     x4, x26, x17
        add     x23, x19, x24
        lsr     x14, x14, #52
        mul     x22, x3, x11
        add     x11, x23, x14
        extr    x25, x11, x2, #20
        lsl     x19, x11, #12
        adcs    x25, x20, x25
        and     x14, x4, x12
        add     x1, x5, x1
        and     x14, x14, x25
        mul     x15, x6, x7
        add     x26, x15, x22
        mul     x6, x6, x3
        lsr     x22, x11, #52
        add     x4, x1, x22
        lsr     x1, x4, #52
        extr    x3, x4, x19, #32
        lsl     x15, x4, #12
        add     x7, x26, x1
        adcs    x23, x8, x3
        extr    x20, x7, x15, #44
        and     x3, x14, x23
        lsr     x19, x7, #44
        adcs    x7, x9, x20
        add     x11, x6, x19
        adc     x4, x16, x11
        lsr     x14, x4, #9
        cmp     xzr, xzr
        and     x15, x3, x7
        orr     x3, x4, #0xfffffffffffffe00
        adcs    xzr, x21, x14
        adcs    xzr, x15, xzr
        adcs    xzr, x3, xzr
        adcs    x11, x21, x14
        and     x14, x11, #0x1ff
        adcs    x1, x10, xzr
        extr    x10, x1, x11, #9
        str     x14, [x0, #64]
        adcs    x14, x13, xzr
        extr    x11, x14, x1, #9
        adcs    x1, x17, xzr
        extr    x4, x1, x14, #9
        stp     x10, x11, [x0]
        adcs    x11, x12, xzr
        extr    x14, x11, x1, #9
        adcs    x10, x25, xzr
        extr    x11, x10, x11, #9
        stp     x4, x14, [x0, #16]
        adcs    x14, x23, xzr
        extr    x10, x14, x10, #9
        adcs    x1, x7, xzr
        stp     x11, x10, [x0, #32]
        extr    x14, x1, x14, #9
        adc     x10, x3, xzr
        extr    x26, x10, x1, #9
        stp     x14, x26, [x0, #48]
        CFI_INC_SP(80)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_mul_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p521:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_DEC_SP(288)
        mov     x20, x0
        mov     x10, #0xFFFFFFFFFFFFFFFF
        stp     x10, x10, [sp, #0]
        stp     x10, x10, [sp, #16]
        stp     x10, x10, [sp, #32]
        stp     x10, x10, [sp, #48]
        mov     x11, #0x1FF
        str     x11, [sp, #64]
        ldr     x8, [x1, #64]
        lsr     x9, x8, #9
        subs    xzr, xzr, xzr
        ldp     x10, x11, [x1]
        adcs    xzr, x10, x9
        adcs    xzr, x11, xzr
        ldp     x12, x13, [x1, #16]
        and     x7, x12, x13
        adcs    xzr, x7, xzr
        ldp     x14, x15, [x1, #32]
        and     x7, x14, x15
        adcs    xzr, x7, xzr
        ldp     x16, x17, [x1, #48]
        and     x7, x16, x17
        adcs    xzr, x7, xzr
        orr     x7, x8, #~0x1FF
        adcs    x7, x7, xzr
        adcs    x10, x10, x9
        adcs    x11, x11, xzr
        adcs    x12, x12, xzr
        adcs    x13, x13, xzr
        adcs    x14, x14, xzr
        adcs    x15, x15, xzr
        adcs    x16, x16, xzr
        adcs    x17, x17, xzr
        adc     x8, x8, xzr
        and     x8, x8, #0x1FF
        stp     x10, x11, [sp, #72]
        stp     x12, x13, [sp, #88]
        stp     x14, x15, [sp, #104]
        stp     x16, x17, [sp, #120]
        str     x8, [sp, #136]
        stp     xzr, xzr, [sp, #144]
        stp     xzr, xzr, [sp, #160]
        stp     xzr, xzr, [sp, #176]
        stp     xzr, xzr, [sp, #192]
        str     xzr, [sp, #208]
        mov     x10, #16
        stp     xzr, xzr, [sp, #216]
        stp     xzr, xzr, [sp, #232]
        stp     xzr, x10, [sp, #248]
        stp     xzr, xzr, [sp, #264]
        str     xzr, [sp, #280]
        mov     x21, #21
        mov     x22, #1
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p521_midloop
Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p521_loop:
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
        ldr     x7, [sp, #0]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #72]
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
        ldr     x8, [sp, #80]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [sp, #0]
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
        str     x5, [sp, #72]
        ldr     x7, [sp, #16]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #88]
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
        str     x3, [sp, #80]
        ldr     x7, [sp, #24]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #96]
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
        str     x4, [sp, #88]
        ldr     x7, [sp, #32]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #104]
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
        str     x2, [sp, #96]
        ldr     x7, [sp, #40]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #112]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [sp, #32]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [sp, #104]
        ldr     x7, [sp, #48]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #120]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [sp, #40]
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
        str     x5, [sp, #112]
        ldr     x7, [sp, #56]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #128]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [sp, #48]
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
        str     x3, [sp, #120]
        ldr     x7, [sp, #64]
        eor     x1, x7, x14
        asr     x3, x1, #63
        and     x3, x3, x10
        neg     x3, x3
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [sp, #136]
        eor     x1, x8, x15
        asr     x0, x1, #63
        and     x0, x0, x11
        sub     x3, x3, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [sp, #56]
        extr    x5, x3, x5, #59
        str     x5, [sp, #64]
        eor     x1, x7, x16
        asr     x5, x1, #63
        and     x5, x5, x12
        neg     x5, x5
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x2, x2, x0
        adc     x5, x5, x1
        eor     x1, x8, x17
        asr     x0, x1, #63
        and     x0, x0, x13
        sub     x5, x5, x0
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x2, x2, x0
        adc     x5, x5, x1
        extr    x4, x2, x4, #59
        str     x4, [sp, #128]
        extr    x2, x5, x2, #59
        str     x2, [sp, #136]
        ldr     x7, [sp, #144]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #216]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #144]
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
        str     x5, [sp, #216]
        adc     x3, x3, x1
        ldr     x7, [sp, #152]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #224]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #152]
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
        str     x3, [sp, #224]
        adc     x4, x4, x1
        ldr     x7, [sp, #160]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #232]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #160]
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
        str     x4, [sp, #232]
        adc     x2, x2, x1
        ldr     x7, [sp, #168]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #240]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        str     x5, [sp, #168]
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
        str     x2, [sp, #240]
        adc     x6, x6, x1
        ldr     x7, [sp, #176]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #248]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x3, x3, x0
        str     x3, [sp, #176]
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
        str     x6, [sp, #248]
        adc     x5, x5, x1
        ldr     x7, [sp, #184]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #256]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #184]
        adc     x2, x2, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        str     x5, [sp, #256]
        adc     x3, x3, x1
        ldr     x7, [sp, #192]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #264]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #192]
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
        str     x3, [sp, #264]
        adc     x4, x4, x1
        ldr     x7, [sp, #200]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #272]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #200]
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
        str     x4, [sp, #272]
        adc     x2, x2, x1
        ldr     x7, [sp, #208]
        eor     x1, x7, x14
        and     x3, x14, x10
        neg     x3, x3
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [sp, #280]
        eor     x1, x8, x15
        and     x0, x15, x11
        sub     x3, x3, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x3, x5, #9
        ldp     x0, x1, [sp, #144]
        add     x6, x6, x3, asr #63
        sub     x5, x5, x6, lsl #9
        adds    x0, x0, x6
        asr     x6, x6, #63
        adcs    x1, x1, x6
        stp     x0, x1, [sp, #144]
        ldp     x0, x1, [sp, #160]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [sp, #160]
        ldp     x0, x1, [sp, #176]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [sp, #176]
        ldp     x0, x1, [sp, #192]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [sp, #192]
        adc     x5, x5, x6
        str     x5, [sp, #208]
        eor     x1, x7, x16
        and     x5, x16, x12
        neg     x5, x5
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x2, x2, x0
        adc     x5, x5, x1
        eor     x1, x8, x17
        and     x0, x17, x13
        sub     x5, x5, x0
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x2, x2, x0
        adc     x5, x5, x1
        extr    x6, x5, x2, #9
        ldp     x0, x1, [sp, #216]
        add     x6, x6, x5, asr #63
        sub     x2, x2, x6, lsl #9
        adds    x0, x0, x6
        asr     x6, x6, #63
        adcs    x1, x1, x6
        stp     x0, x1, [sp, #216]
        ldp     x0, x1, [sp, #232]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [sp, #232]
        ldp     x0, x1, [sp, #248]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [sp, #248]
        ldp     x0, x1, [sp, #264]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [sp, #264]
        adc     x2, x2, x6
        str     x2, [sp, #280]
Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p521_midloop:
        mov     x1, x22
        ldr     x2, [sp, #0]
        ldr     x3, [sp, #72]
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
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p521_loop
        ldr     x0, [sp, #0]
        ldr     x1, [sp, #72]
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
        ldr     x7, [sp, #144]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #216]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #144]
        adc     x2, x2, x1
        ldr     x7, [sp, #152]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #224]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #152]
        adc     x6, x6, x1
        ldr     x7, [sp, #160]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #232]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #160]
        adc     x5, x5, x1
        ldr     x7, [sp, #168]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #240]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        str     x5, [sp, #168]
        adc     x3, x3, x1
        ldr     x7, [sp, #176]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #248]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x3, x3, x0
        str     x3, [sp, #176]
        adc     x4, x4, x1
        ldr     x7, [sp, #184]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #256]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #184]
        adc     x2, x2, x1
        ldr     x7, [sp, #192]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #264]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #192]
        adc     x6, x6, x1
        ldr     x7, [sp, #200]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #272]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #200]
        adc     x5, x5, x1
        ldr     x7, [sp, #208]
        eor     x1, x7, x14
        and     x3, x14, x10
        neg     x3, x3
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [sp, #280]
        eor     x1, x8, x15
        and     x0, x15, x11
        sub     x3, x3, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x3, x5, #9
        ldp     x10, x11, [sp, #144]
        add     x6, x6, x3, asr #63
        sub     x5, x5, x6, lsl #9
        adds    x10, x10, x6
        asr     x6, x6, #63
        adcs    x11, x11, x6
        ldp     x12, x13, [sp, #160]
        adcs    x12, x12, x6
        adcs    x13, x13, x6
        ldp     x14, x15, [sp, #176]
        adcs    x14, x14, x6
        adcs    x15, x15, x6
        ldp     x16, x17, [sp, #192]
        adcs    x16, x16, x6
        adcs    x17, x17, x6
        adc     x19, x5, x6
        subs    x0, x10, #-1
        adcs    x1, x11, xzr
        adcs    x2, x12, xzr
        adcs    x3, x13, xzr
        adcs    x4, x14, xzr
        adcs    x5, x15, xzr
        adcs    x6, x16, xzr
        adcs    x7, x17, xzr
        mov     x8, #0x1FF
        sbcs    x8, x19, x8
        csel    x0, x0, x10, cs
        csel    x1, x1, x11, cs
        csel    x2, x2, x12, cs
        csel    x3, x3, x13, cs
        csel    x4, x4, x14, cs
        csel    x5, x5, x15, cs
        csel    x6, x6, x16, cs
        csel    x7, x7, x17, cs
        csel    x8, x8, x19, cs
        stp     x0, x1, [x20]
        stp     x2, x3, [x20, #16]
        stp     x4, x5, [x20, #32]
        stp     x6, x7, [x20, #48]
        str     x8, [x20, #64]
        CFI_INC_SP(288)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_bignum_inv_p521)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y (9 little-endian words each), 4608
// bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table), 4608
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

.balign 16
S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table):

// 1 * G

        .quad   0xf97e7e31c2e5bd66, 0x3348b3c1856a429b
        .quad   0xfe1dc127a2ffa8de, 0xa14b5e77efe75928
        .quad   0xf828af606b4d3dba, 0x9c648139053fb521
        .quad   0x9e3ecb662395b442, 0x858e06b70404e9cd
        .quad   0x00000000000000c6, 0x88be94769fd16650
        .quad   0x353c7086a272c240, 0xc550b9013fad0761
        .quad   0x97ee72995ef42640, 0x17afbd17273e662c
        .quad   0x98f54449579b4468, 0x5c8a5fb42c7d1bd9
        .quad   0x39296a789a3bc004, 0x0000000000000118

// 3 * G

        .quad   0xa5919d2ede37ad7d, 0xaeb490862c32ea05
        .quad   0x1da6bd16b59fe21b, 0xad3f164a3a483205
        .quad   0xe5ad7a112d7a8dd1, 0xb52a6e5b123d9ab9
        .quad   0xd91d6a64b5959479, 0x3d352443de29195d
        .quad   0x00000000000001a7, 0x5f588ca1ee86c0e5
        .quad   0xf105c9bc93a59042, 0x2d5aced1dec3c70c
        .quad   0x2e2dd4cf8dc575b0, 0xd2f8ab1fa355ceec
        .quad   0xf1557fa82a9d0317, 0x979f86c6cab814f2
        .quad   0x9b03b97dfa62ddd9, 0x000000000000013e

// 5 * G

        .quad   0xd5ab5096ec8f3078, 0x29d7e1e6d8931738
        .quad   0x7112feaf137e79a3, 0x383c0c6d5e301423
        .quad   0xcf03dab8f177ace4, 0x7a596efdb53f0d24
        .quad   0x3dbc3391c04eb0bf, 0x2bf3c52927a432c7
        .quad   0x0000000000000065, 0x173cc3e8deb090cb
        .quad   0xd1f007257354f7f8, 0x311540211cf5ff79
        .quad   0xbb6897c9072cf374, 0xedd817c9a0347087
        .quad   0x1cd8fe8e872e0051, 0x8a2b73114a811291
        .quad   0xe6ef1bdd6601d6ec, 0x000000000000015b

// 7 * G

        .quad   0x01cead882816ecd4, 0x6f953f50fdc2619a
        .quad   0xc9a6df30dce3bbc4, 0x8c308d0abfc698d8
        .quad   0xf018d2c2f7114c5d, 0x5f22e0e8f5483228
        .quad   0xeeb65fda0b073a0c, 0xd5d1d99d5b7f6346
        .quad   0x0000000000000056, 0x5c6b8bc90525251b
        .quad   0x9e76712a5ddefc7b, 0x9523a34591ce1a5f
        .quad   0x6bd0f293cdec9e2b, 0x71dbd98a26cbde55
        .quad   0xb5c582d02824f0dd, 0xd1d8317a39d68478
        .quad   0x2d1b7d9baaa2a110, 0x000000000000003d

// 9 * G

        .quad   0x1f45627967cbe207, 0x4f50babd85cd2866
        .quad   0xf3c556df725a318f, 0x7429e1396134da35
        .quad   0x2c4ab145b8c6b665, 0xed34541b98874699
        .quad   0xa2f5bf157156d488, 0x5389e359e1e21826
        .quad   0x0000000000000158, 0x3aa0ea86b9ad2a4e
        .quad   0x736c2ae928880f34, 0x0ff56ecf4abfd87d
        .quad   0x0d69e5756057ac84, 0xc825ba263ddb446e
        .quad   0x3088a654ee1cebb6, 0x0b55557a27ae938e
        .quad   0x2e618c9a8aedf39f, 0x000000000000002a

// 11 * G

        .quad   0xecc0e02dda0cdb9a, 0x015c024fa4c9a902
        .quad   0xd19b1aebe3191085, 0xf3dbc5332663da1b
        .quad   0x43ef2c54f2991652, 0xed5dc7ed7c178495
        .quad   0x6f1a39573b4315cf, 0x75841259fdedff54
        .quad   0x000000000000008a, 0x58874f92ce48c808
        .quad   0xdcac80e3f4819b5d, 0x3892331914a95336
        .quad   0x1bc8a90e8b42a4ab, 0xed2e95d4e0b9b82b
        .quad   0x3add566210bd0493, 0x9d0ca877054fb229
        .quad   0xfb303fcbba212984, 0x0000000000000096

// 13 * G

        .quad   0x1887848d32fbcda7, 0x4bec3b00ab38eff8
        .quad   0x3550a5e79ab88ee9, 0x32c45908e03c996a
        .quad   0x4eedd2beaf5b8661, 0x93f736cde1b4c238
        .quad   0xd7865d2b4924861a, 0x3e98f984c396ad9c
        .quad   0x000000000000007e, 0x291a01fb022a71c9
        .quad   0x6199eaaf9117e9f7, 0x26dfdd351cbfbbc3
        .quad   0xc1bd5d5838bc763f, 0x9c7a67ae5c1e212a
        .quad   0xced50a386d5421c6, 0x1a1926daa3ed5a08
        .quad   0xee58eb6d781feda9, 0x0000000000000108

// 15 * G

        .quad   0xe9afe337bcb8db55, 0x9b8d96981e3f92bd
        .quad   0x7875bd1c8fc0331d, 0xb91cce27dbd00ffe
        .quad   0xd697b532df128e11, 0xb8fbcc30b40a0852
        .quad   0x41558fc546d4300f, 0x6ad89abcb92465f0
        .quad   0x000000000000006b, 0x56343480a1475465
        .quad   0x46fd90cc446abdd9, 0x2148e2232c96c992
        .quad   0x7e9062c899470a80, 0x4b62106997485ed5
        .quad   0xdf0496a9bad20cba, 0x7ce64d2333edbf63
        .quad   0x68da271571391d6a, 0x00000000000001b4

// 17 * G

        .quad   0x76f817a853110ae0, 0xf8c3042af0d1a410
        .quad   0xdf4e799b5681380f, 0x760a69e674fe0287
        .quad   0xd66524f269250858, 0x99ee9e269fa2b3b4
        .quad   0xa0b874645923906a, 0x0ddb707f130eda13
        .quad   0x00000000000001b0, 0x35b9cb7c70e64647
        .quad   0xe6905594c2b755f5, 0xd2f6757f16adf420
        .quad   0xf9da564ef6dd0bf0, 0x8d68ac2b22a1323d
        .quad   0xb799534cf69910a9, 0xc111d4e4aeddd106
        .quad   0x683f1d7db16576db, 0x0000000000000085

// 19 * G

        .quad   0x78ff0b2418d6a19b, 0xfecf431e725bbde4
        .quad   0x9232557d7a45970d, 0xfa3b309636266967
        .quad   0xfff0acdb3790e7f1, 0x45b77e0755df547e
        .quad   0xc0f948c2d5a1a072, 0x8dcce486419c3487
        .quad   0x0000000000000099, 0xa9091a695bfd0575
        .quad   0xf5a4d89ea9fbfe44, 0xb0ec39991631c377
        .quad   0x73ad963ff2eb8cf9, 0xcc50eee365457727
        .quad   0x67d28aee2b7bcf4a, 0xc3942497535b245d
        .quad   0xd5da0626a021ed5c, 0x0000000000000137

// 21 * G

        .quad   0x42ef399693c8c9ed, 0x37ac920393a46d2d
        .quad   0xd9497eaed827d75b, 0x46257eae4d62a309
        .quad   0x19523e759c467fa9, 0x268bb98c2ed15e98
        .quad   0x3cc8550859ed3b10, 0xcbb2c11a742bd2fb
        .quad   0x00000000000001a1, 0xe60bc43c9cba4df5
        .quad   0x7c9b0f17649ccb61, 0xbeb43a372c63eec5
        .quad   0xdf741a53da483295, 0x180a296f6bafa7f7
        .quad   0xe83c0059c5193e6c, 0x2c12da7c5e40ce62
        .quad   0x209d7d4f8eeb3d48, 0x000000000000011a

// 23 * G

        .quad   0xa1c6a5ece2af535c, 0x07e1f1ac26ae5806
        .quad   0xe9e3f8e9a5ec53e2, 0x1f6f83fc9af5b0af
        .quad   0x490d234d0cdd4510, 0xee7a39ba785fb282
        .quad   0xdb1cacec5f547b8e, 0x0b275d7290159376
        .quad   0x00000000000001ae, 0xd815c3536fa0d000
        .quad   0x213b4450a8d23856, 0x3c27b27bb07dd0c2
        .quad   0x10843361ee97fcf4, 0xb431647844c2dc0e
        .quad   0x7d759ff890d05832, 0x68a2858fc068471c
        .quad   0xc97a825e53853806, 0x00000000000000f2

// 25 * G

        .quad   0x3f8c2460bf70ace0, 0xe41e0eb1c25d3fb1
        .quad   0x56e87e2aa648ff27, 0xa91856917c36ee4d
        .quad   0x1c772c8c5499994a, 0x0073102651b107b1
        .quad   0xa35874a6f5dff9d2, 0xe84c6d5c5a9a1834
        .quad   0x0000000000000154, 0x4325bce404c78230
        .quad   0xeede2a54672e6b6d, 0xd1e2370a6a5972f5
        .quad   0xdee3543572fbc1a0, 0xf66c2888151666a6
        .quad   0x15a923eb0022a0c7, 0xe22a28f80bb60d3f
        .quad   0x0fdce9171910473a, 0x00000000000000cd

// 27 * G

        .quad   0x357643017002d68b, 0xb215604492ec4568
        .quad   0x51353aeda0d3163c, 0x80b2123da719d483
        .quad   0x33f35187e135854d, 0x8739535d0e4f862c
        .quad   0x62a4d4eb889e646f, 0x373edf8218f9b6a7
        .quad   0x0000000000000160, 0xf3e6aeca5d90b740
        .quad   0x463ffe709d45acb3, 0x13b874f4a8bb572e
        .quad   0x1efa491ed92ebc54, 0x4a56f78e1a1b2201
        .quad   0x9fd193c5cf52c3bb, 0xe5828401ac06a3fa
        .quad   0x597050014dcfe1c5, 0x00000000000000f1

// 29 * G

        .quad   0x2c3927618eda25dc, 0xf33d8595d51f6d96
        .quad   0x4003ab8e847ffb9e, 0x5ca9bc06876d7291
        .quad   0x28bef38f7664a130, 0xf9f45131e86265ec
        .quad   0xb3c1fbfcb65a085f, 0xc644d6c94b68287d
        .quad   0x0000000000000174, 0x187bbbc4821a0c30
        .quad   0x0679927c26ebbfbd, 0x50c2732d706d303f
        .quad   0xbe0e21952ce0d90b, 0xb5cf5eb795ad34b7
        .quad   0x0233ef8fcb6441fc, 0x05acc95b41b7b782
        .quad   0xf3a7c2f87f419e68, 0x000000000000011a

// 31 * G

        .quad   0x2257d0e0c16a8803, 0x0dcfb5e488e24812
        .quad   0xfc14c1ac09cd6b22, 0xd65543a904c9d429
        .quad   0x7260a83ca5e7726c, 0xb574589657c2a661
        .quad   0x006a58cdb7307b7d, 0xe9920cf30f0c6615
        .quad   0x00000000000000d8, 0xca4677c739792d19
        .quad   0xaa1bd97c7b54318a, 0x139a868cae4cc263
        .quad   0xf76b8c3244d14790, 0x0aefb72cbed1aa30
        .quad   0x8b5406328f10c806, 0xdf09c13a214a30ec
        .quad   0xb023b5454a663987, 0x0000000000000127

// 33 * G

        .quad   0x5ea2e1fc649f308d, 0xa5ec59186b2ed12d
        .quad   0xe9a519a57aa53ac2, 0xabdbea7e2b77ef1a
        .quad   0xf381421a74236df0, 0x52086d482be92613
        .quad   0x8c76eb4e3c76f58e, 0x4195f0978fb969e6
        .quad   0x0000000000000028, 0x6be95a3dd3e11c4d
        .quad   0x88effd5c228b58f3, 0x00bd7216c16deb3a
        .quad   0xe7656ecbf3d138bf, 0x9e016769614ac5f2
        .quad   0x24d513abe063c663, 0x7b7a3bc869056d3a
        .quad   0x43eb08c656dc636b, 0x000000000000007e

// 35 * G

        .quad   0xdc1039c9ccd7d718, 0xa92ff614b5dcc8d8
        .quad   0xee4a618608f6b2ce, 0xb4806c84fda74023
        .quad   0xc4a780b56f97392b, 0xa267a642b593e0bf
        .quad   0x398b62069e0ba392, 0xc300757549630a78
        .quad   0x00000000000000dd, 0x3eb1d3ef241e07f4
        .quad   0xdeba4db422640a4d, 0x5c212522ee69e797
        .quad   0x9ab1178bd2c70142, 0x462796591a31db50
        .quad   0xa510936cb5d85bcf, 0x1b83431f0c30dbbf
        .quad   0xbd2d07f6ac7fc5cc, 0x00000000000000c1

// 37 * G

        .quad   0xf1ac4d59b557a36f, 0x8c64e76ae4780273
        .quad   0x0e58e26ee0980df2, 0xbd445763a2885604
        .quad   0x29ed0ae6af9d5749, 0xc35c5d56c1d59e42
        .quad   0x39e798352ded5867, 0x4f64a6c21832b671
        .quad   0x0000000000000094, 0x312bf98394fb2a03
        .quad   0x31a4be4056988296, 0xb85c564995a057c3
        .quad   0xdcbdbc2471c83f81, 0x26317da6b7991305
        .quad   0xfe4e6ff21865f859, 0x0c4b9624f26cb192
        .quad   0xb7ee1b02028ab741, 0x0000000000000150

// 39 * G

        .quad   0x0b704119ee33b77c, 0x5b4fa1d48083af67
        .quad   0xac0bf434e5fa3179, 0x256b0cc58626a1e2
        .quad   0x38d9fd62359c6ea7, 0x9e9661a49b5b9072
        .quad   0x5264126356a49902, 0xa0b8f411fbad6075
        .quad   0x0000000000000124, 0xd8dcdc61228b61a6
        .quad   0xf212e74b698e40ab, 0xa3caf2415944e762
        .quad   0x18dc59feb96825aa, 0xdc0b1240c690db48
        .quad   0x68937baa8796154c, 0x602a9a406bbd399c
        .quad   0x29616edc7335dce3, 0x0000000000000010

// 41 * G

        .quad   0x8e00ce952624381e, 0xddfda1a522cc2af6
        .quad   0x4c08c3ddc8297bfa, 0x16b931eaf495ccce
        .quad   0x85b85f23864a60c8, 0x52a523e4b28998a6
        .quad   0x63ebfd9d28830825, 0xa140ed79e85e24a7
        .quad   0x0000000000000175, 0xebeb760ec1028ecf
        .quad   0xf75dd758e7f3a3ec, 0x052a6e551fa28ebd
        .quad   0xb39e0e11ecf327da, 0x23de821b22c82111
        .quad   0xab59e580e9ee5632, 0x36f21343ca399be7
        .quad   0x9696d71855e2d4ed, 0x00000000000001b0

// 43 * G

        .quad   0x713e3083224f497e, 0x51f0b62fdee07d20
        .quad   0xa3a74e7a9b3d85ca, 0xfc66ad7aed7d37dd
        .quad   0x8ef0f94438fea396, 0x70678aa2ec1419af
        .quad   0xd55022d90544d8a0, 0x0148a165ec58e4fe
        .quad   0x000000000000018c, 0x895829067683adbf
        .quad   0x94edb92f76b688d2, 0x932d602b547ce17a
        .quad   0x67fd6098879b1cf1, 0x7a3037819f1a0bec
        .quad   0x2677e91db1d144cd, 0xebf7a83c7aa3bf24
        .quad   0xbbaa1f099e78869a, 0x000000000000010a

// 45 * G

        .quad   0xa32dec600fc95c1a, 0xc2954607b66b70c4
        .quad   0xdc8ea1ace5703f0f, 0x79189b7df8a1f2d9
        .quad   0x7b2df5e3f1972867, 0x7a58f7f28c147cc0
        .quad   0x79596b8fff2bc020, 0x69d186aca09e53b8
        .quad   0x0000000000000049, 0x9498a7cd000903a9
        .quad   0x3463f5d90b37564f, 0xe6ed9e879be328e1
        .quad   0xb8d5b2802eadae85, 0x35584a1bbcdb40a9
        .quad   0x15862a4232708841, 0x4d6ac21f3149fc7b
        .quad   0x1ec9b50cd8d3847d, 0x00000000000001e8

// 47 * G

        .quad   0x2fda63c9abd59d11, 0x0a56a130d1ecbb67
        .quad   0x9cee75a3a9c4dd66, 0x381864a0b9e922ac
        .quad   0x97233106c71dd0b2, 0xe4e4fe2714033ff8
        .quad   0x9cf5083ecc35882c, 0xe31f8907048afd5f
        .quad   0x00000000000000af, 0xd3065d2f1d90e1d6
        .quad   0x11ca41599f10673b, 0xebb760f478d825e7
        .quad   0x9276080b904982a6, 0xecea7f3276f06497
        .quad   0x605f079349209f88, 0xb4290cbbb54ff69a
        .quad   0xf95dc8657275fe9d, 0x0000000000000012

// 49 * G

        .quad   0x0c8cb45049efc0ad, 0x7258dab1ac4c04ca
        .quad   0x91d8c84e2e345fa8, 0x6bc2a2df52f62842
        .quad   0xf581b8b111dea9eb, 0x9d45c347ae499839
        .quad   0xcba40a63bbaba0d3, 0xcb98fa3c0b8c1d57
        .quad   0x00000000000000a5, 0x0b9bf46a2c8884b4
        .quad   0x4b963fbfb0b88b1d, 0x0c10f2ceebb72bb4
        .quad   0x5dd9775543d575c2, 0xb072c39d9da8bf83
        .quad   0x749ee467877e5b7e, 0x1409b01bf72e151b
        .quad   0xdc95654090d77b97, 0x0000000000000015

// 51 * G

        .quad   0xa8d916fffbcc9504, 0xfba689ef1d7be2dd
        .quad   0x1321ae1b1054cbc0, 0xc2edfe6af07390df
        .quad   0x3ba316cbf9beea26, 0xfdf9f5bde34fe9ba
        .quad   0x025d93b68145f3cc, 0x395ba51e278415a2
        .quad   0x0000000000000168, 0x8eb9c45edd5c087b
        .quad   0x0600aabed3a89e18, 0x849c36096e3aeba5
        .quad   0x97bc2b68badb600c, 0x24e5b174adeb9b3c
        .quad   0x52dd878f21c480ce, 0x39d9531942d3f579
        .quad   0xcc10f3ca041a2456, 0x0000000000000071

// 53 * G

        .quad   0x6285684cccb69906, 0x08153da9c9880816
        .quad   0xd3af581fba4fe12b, 0x4e210e637209a78e
        .quad   0x27e82f6f948100c4, 0xf8688be916895fb7
        .quad   0x7b3d0ffd310306df, 0xf6e249195ee693f7
        .quad   0x0000000000000143, 0xfd6ddaddd40c7861
        .quad   0x040a3dfbc4abee6a, 0x0f6a7a9de3b4cf8c
        .quad   0x4fdf64f503cf3bb3, 0x35437e8053d10cb1
        .quad   0x7dc73fdde42c2169, 0xc5611a0257510987
        .quad   0x3e8fcc9618eb2a74, 0x0000000000000105

// 55 * G

        .quad   0x84ad7ccebd470f5e, 0x7fe9ab4bda96ac4e
        .quad   0xbe17486b1e0b549a, 0x8cca93917cad27e6
        .quad   0x6472d4028e8da1a1, 0x7cb03e9fd9d0a79d
        .quad   0xb551e4155c6daca9, 0x52fc4b6d310ce7c4
        .quad   0x000000000000004b, 0x7a196cd230a36ef2
        .quad   0xfa03a23006a096ea, 0xd69609e345b53586
        .quad   0x10aa85895c5a084c, 0x00fb114a7dbae155
        .quad   0x619f44311a16a0b6, 0x385ea7907a1a7b2e
        .quad   0x85e54fe81461ae21, 0x0000000000000035

// 57 * G

        .quad   0x3475330a4e9a13e2, 0x8372c8fff95c8450
        .quad   0xf66fd5bc64b8a520, 0x4af300bbde9118b2
        .quad   0xef3c6d77a521b9f8, 0x5a8defe72e6dbf85
        .quad   0x4463da75efb25ffa, 0x53c3e7fcf3c902e0
        .quad   0x00000000000000dc, 0x33ad7f7fd9c4248f
        .quad   0xa9493190c62a5532, 0x4a3f82056a929f73
        .quad   0x3482530d0d3bd86a, 0xb62e7eb390dff3ea
        .quad   0xb13d0dd2caf9d989, 0x68073ee6c4d4f8f7
        .quad   0xe88fccd4fdbd992b, 0x0000000000000074

// 59 * G

        .quad   0x63be8a26eb16686b, 0xcba8524ec3472088
        .quad   0x1a90342d64373a8a, 0x055693c9b1344c69
        .quad   0xaae5c2934c222920, 0xc7223c5d98901999
        .quad   0x063c60342df29ead, 0xaeb454ad31876773
        .quad   0x0000000000000035, 0xcf4aa03c5381fa2e
        .quad   0xfd82c38cfaffe51a, 0xc9fd5fddd64ffec3
        .quad   0xb8cf8c44bc83d0b8, 0xe22f2ef3cb6efd45
        .quad   0x15a48db3660903f4, 0xdb0b0ca0aff1ba7f
        .quad   0x7ecbec147e7e43b4, 0x0000000000000018

// 61 * G

        .quad   0xcb53d8cfcfc376a1, 0x952bad1671543c41
        .quad   0xa5e7fce59a7b32d7, 0x7193c11a77dc0b39
        .quad   0x4cd724b1be8b1717, 0x8b6cd17d5b660d1a
        .quad   0x92ca7c732a1c7d8f, 0x544c4a011407425c
        .quad   0x0000000000000115, 0xb8eff8cd4a17604b
        .quad   0x56f22ee9c3fe5e24, 0xa834ff603afa032b
        .quad   0x03f78d54b7f553a8, 0xec097a3aed58c6a0
        .quad   0x79af485fef422cbf, 0x07996d2a399c872c
        .quad   0x3df9c6c0ac6485b3, 0x0000000000000115

// 63 * G

        .quad   0x0f5beb6fce8888e5, 0x75af7d025770ac8d
        .quad   0xc63996847586265e, 0x3ae99661308e125e
        .quad   0xe7f54fe4d51b0845, 0x1ca21b5affa0ddc1
        .quad   0xe82f799acb0a6e8e, 0x32753b64640c457f
        .quad   0x00000000000001c1, 0xe9d15ad2a03dba15
        .quad   0xaf657b5bf664a2ac, 0x13f78f82f0071283
        .quad   0x05d3dbdcec1896bc, 0x595e8c353aa22380
        .quad   0x1a9e093286414006, 0x6d81ac89b205d796
        .quad   0x47e184197a053817, 0x0000000000000153
