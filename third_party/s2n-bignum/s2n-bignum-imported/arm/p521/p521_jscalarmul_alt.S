// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for P-521
// Input scalar[9], point[27]; output res[27]
//
// extern void p521_jscalarmul_alt
//   (uint64_t res[static 27],
//    const uint64_t scalar[static 9],
//    const uint64_t point[static 27]);
//
// This function is a variant of its affine point version p521_scalarmul.
// Here, input and output points are assumed to be in Jacobian form with
// a triple (x,y,z) representing the affine point (x/z^2,y/z^3) when
// z is nonzero or the point at infinity (group identity) if z = 0.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-521, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_521) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmul_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmul_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmul_alt)

        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 72
#define JACSIZE (3*NUMSIZE)

// Safe copies of input res and additional values in variables.

#define tabup x15
#define bf x16
#define sgn x17
#define j x19
#define res x20

// Intermediate variables on the stack. The accumulator "acc" is in radix
// 2^58 Jacobian form. The table "tab" holds the 16 points i * P for
// i = 1, ..., 16 in affine form (x,y), saturated and reduced, each entry of
// size 2 * NUMSIZE, the entry for i * P at offset (i - 1) * 2 * NUMSIZE. It
// starts out holding the reduced input point and is built from a table of
// the same points in radix 2^58 Jacobian form (entries of size JACSIZE) at
// sp + 2808. The batch inversion for that uses 14 field elements from
// sp + 6264 for the prefix products and five more from sp + 7272. In the
// main loop, the mixed additions write the table entry for the next digit
// to "tabnext" at sp + 7640 (= tab + 7136).

#define scalarb sp, #(0*NUMSIZE)
#define acc sp, #(1*NUMSIZE)
#define tabent sp, #(4*NUMSIZE)

#define tab sp, #(7*NUMSIZE)

// Round up to maintain stack alignment

#define NSPACE 8192

#define selectaff(I)                            \
        cmp     bf, #(1*I) __LF                      \
        ldp     x10, x11, [tabup] __LF               \
        csel    x0, x10, x0, eq __LF                 \
        csel    x1, x11, x1, eq __LF                 \
        ldp     x10, x11, [tabup, #16] __LF          \
        csel    x2, x10, x2, eq __LF                 \
        csel    x3, x11, x3, eq __LF                 \
        ldp     x10, x11, [tabup, #32] __LF          \
        csel    x4, x10, x4, eq __LF                 \
        csel    x5, x11, x5, eq __LF                 \
        ldp     x10, x11, [tabup, #48] __LF          \
        csel    x6, x10, x6, eq __LF                 \
        csel    x7, x11, x7, eq __LF                 \
        ldr     x10, [tabup, #64] __LF               \
        csel    x8, x10, x8, eq __LF                 \
        add     tabup, tabup, #(2*NUMSIZE)

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                            \
        movk    nn, n1, lsl #16 __LF                                   \
        movk    nn, n2, lsl #32 __LF                                   \
        movk    nn, n3, lsl #48

S2N_BN_SYMBOL(p521_jscalarmul_alt):
        CFI_START

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument; others get processed early.

        mov     res, x0

// Reduce the input scalar mod n_521 and store it to "scalarb".

        mov     x19, x2
        add     x0, scalarb
        CFI_BL(Lp521_jscalarmul_alt_bignum_mod_n521_9)
        mov     x2, x19

// Set the tab[0] table entry to the input point = 1 * P, but also
// reduce all coordinates modulo p. In principle we assume reduction
// as a precondition, but this reduces the scope for surprise, e.g.
// making sure that any input with z = 0 is treated as zero, even
// if the other coordinates are not in fact reduced.

        add     x0, tab
        mov     x1, x19
        CFI_BL(Lp521_jscalarmul_alt_bignum_mod_p521_9)

        add     x0, tab+NUMSIZE
        add     x1, x19, #NUMSIZE
        CFI_BL(Lp521_jscalarmul_alt_bignum_mod_p521_9)

        add     x0, tab+2*NUMSIZE
        add     x1, x19, #(2*NUMSIZE)
        CFI_BL(Lp521_jscalarmul_alt_bignum_mod_p521_9)

// If bit 520 of the scalar is set, then negate the scalar mod n_521,
// i.e. do scalar |-> n_521 - scalar, and also the point to compensate
// by negating its y coordinate. This further step is not needed by
// the indexing scheme (the top window is only a couple of bits either
// way), but is convenient to exclude a problem with the specific value
// scalar = n_521 - 18, where the last Jacobian addition is of the form
// (n_521 - 9) * P + -(9 * P) and hence is a degenerate doubling case.

        ldp     x0, x1, [scalarb]
        movbig(x10, #0xbb6f, #0xb71e, #0x9138, #0x6409)
        subs    x10, x10, x0
        movbig(x11, #0x3bb5, #0xc9b8, #0x899c, #0x47ae)
        sbcs    x11, x11, x1
        ldp     x2, x3, [scalarb+16]
        movbig(x12, #0x7fcc, #0x0148, #0xf709, #0xa5d0)
        sbcs    x12, x12, x2
        movbig(x13, #0x5186, #0x8783, #0xbf2f, #0x966b)
        sbcs    x13, x13, x3
        ldp     x4, x5, [scalarb+32]
        mov     x14, 0xfffffffffffffffa
        sbcs    x14, x14, x4
        mov     x15, 0xffffffffffffffff
        sbcs    x15, x15, x5
        ldp     x6, x7, [scalarb+48]
        mov     x16, 0xffffffffffffffff
        sbcs    x16, x16, x6
        mov     x17, 0xffffffffffffffff
        sbcs    x17, x17, x7
        ldr     x8, [scalarb+64]
        mov     x19, 0x00000000000001ff
        sbc     x19, x19, x8
        tst     x8, 0x100
        csetm   x9, ne
        csel    x0, x10, x0, ne
        csel    x1, x11, x1, ne
        csel    x2, x12, x2, ne
        csel    x3, x13, x3, ne
        csel    x4, x14, x4, ne
        csel    x5, x15, x5, ne
        csel    x6, x16, x6, ne
        csel    x7, x17, x7, ne
        csel    x8, x19, x8, ne
        stp     x0, x1, [scalarb]
        stp     x2, x3, [scalarb+16]
        stp     x4, x5, [scalarb+32]
        stp     x6, x7, [scalarb+48]
        str     x8, [scalarb+64]

        add     tabup, tab
        ldp     x0, x1, [tabup, #NUMSIZE]
        ldp     x2, x3, [tabup, #NUMSIZE+16]
        ldp     x4, x5, [tabup, #NUMSIZE+32]
        ldp     x6, x7, [tabup, #NUMSIZE+48]
        ldr     x8, [tabup, #NUMSIZE+64]
        orr     x10, x0, x1
        orr     x11, x2, x3
        orr     x12, x4, x5
        orr     x13, x6, x7
        orr     x10, x10, x11
        orr     x12, x12, x13
        orr     x12, x12, x8
        orr     x10, x10, x12
        cmp     x10, xzr
        csel    x9, x9, xzr, ne
        eor     x0, x0, x9
        eor     x1, x1, x9
        eor     x2, x2, x9
        eor     x3, x3, x9
        eor     x4, x4, x9
        eor     x5, x5, x9
        eor     x6, x6, x9
        eor     x7, x7, x9
        and     x9, x9, #0x1FF
        eor     x8, x8, x9
        stp     x0, x1, [tabup, #NUMSIZE]
        stp     x2, x3, [tabup, #NUMSIZE+16]
        stp     x4, x5, [tabup, #NUMSIZE+32]
        stp     x6, x7, [tabup, #NUMSIZE+48]
        str     x8, [tabup, #NUMSIZE+64]

// Make the table 1P..16P in radix 2^58 Jacobian form at sp + 2808, the
// entry for i * P at offset (i - 1) * JACSIZE, by 8 doublings and 7
// additions, starting from the radix 2^58 form of the reduced input

        add     x0, sp, #2808
        add     x1, sp, #504
        CFI_BL(Lp521_jscalarmul_alt_fromsat)
        add     x0, sp, #3024
        add     x1, sp, #2808
        CFI_BL(Lp521_jscalarmul_alt_jdouble)
        add     x0, sp, #3240
        add     x1, sp, #3024
        add     x2, sp, #2808
        CFI_BL(Lp521_jscalarmul_alt_jadd)
        add     x0, sp, #3456
        add     x1, sp, #3024
        CFI_BL(Lp521_jscalarmul_alt_jdouble)
        add     x0, sp, #3672
        add     x1, sp, #3456
        add     x2, sp, #2808
        CFI_BL(Lp521_jscalarmul_alt_jadd)
        add     x0, sp, #3888
        add     x1, sp, #3240
        CFI_BL(Lp521_jscalarmul_alt_jdouble)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #8
        add     x1, sp, #3888
        add     x2, sp, #2808
        CFI_BL(Lp521_jscalarmul_alt_jadd)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #224
        add     x1, sp, #3456
        CFI_BL(Lp521_jscalarmul_alt_jdouble)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #440
        add     x1, sp, #1, lsl #12
        add     x1, x1, #224
        add     x2, sp, #2808
        CFI_BL(Lp521_jscalarmul_alt_jadd)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #656
        add     x1, sp, #3672
        CFI_BL(Lp521_jscalarmul_alt_jdouble)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #872
        add     x1, sp, #1, lsl #12
        add     x1, x1, #656
        add     x2, sp, #2808
        CFI_BL(Lp521_jscalarmul_alt_jadd)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1088
        add     x1, sp, #3888
        CFI_BL(Lp521_jscalarmul_alt_jdouble)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1304
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1088
        add     x2, sp, #2808
        CFI_BL(Lp521_jscalarmul_alt_jadd)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1520
        add     x1, sp, #1, lsl #12
        add     x1, x1, #8
        CFI_BL(Lp521_jscalarmul_alt_jdouble)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1736
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1520
        add     x2, sp, #2808
        CFI_BL(Lp521_jscalarmul_alt_jadd)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1952
        add     x1, sp, #1, lsl #12
        add     x1, x1, #224
        CFI_BL(Lp521_jscalarmul_alt_jdouble)

// Convert the table to affine form (x,y), saturated and reduced, in "tab",
// by a batch inversion. Writing z_i for the z coordinate of (i + 1) * P,
// first form the prefix products c_i = z_0 * ... * z_i for i = 1, ..., 14
// at sp + 6264, and then inv = 1 / c_15 where c_15 = c_14 * z_15. (For a
// point on the curve c_15 = 0 exactly if the input z is 0, and then
// inv = 0 and all the entries become (0,0).)

        add     x0, sp, #1, lsl #12
        add     x0, x0, #2168
        add     x1, sp, #2952
        add     x2, sp, #3168
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2240
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2168
        add     x2, sp, #3384
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2312
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2240
        add     x2, sp, #3600
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2384
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2312
        add     x2, sp, #3816
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2456
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2384
        add     x2, sp, #4032
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2528
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2456
        add     x2, sp, #1, lsl #12
        add     x2, x2, #152
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2600
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2528
        add     x2, sp, #1, lsl #12
        add     x2, x2, #368
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2672
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2600
        add     x2, sp, #1, lsl #12
        add     x2, x2, #584
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2744
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2672
        add     x2, sp, #1, lsl #12
        add     x2, x2, #800
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2816
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2744
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1016
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2888
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2816
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1232
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2960
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2888
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1448
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3032
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2960
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1664
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3104
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3032
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1880
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3104
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2096
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3464
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3464
        CFI_BL(Lp521_jscalarmul_alt_bignum_inv_p521)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_fromsat1)

// Backward pass over the entries i = 15, ..., 0 with inv = 1 / c_i:
// zinv = inv * c_(i-1) = 1 / z_i and inv := inv * z_i = 1 / c_(i-1)
// (zinv = inv itself for i = 0), then x * zinv^2 = x / z_i^2 and
// y * zinv^3 = y / z_i^3 go into the entry of "tab" for (i + 1) * P.
// Entry i = 15:

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3104
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2096
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1952
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2664
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2024
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2736
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 14

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3032
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1880
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1736
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2520
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1808
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2592
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 13

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2960
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1664
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1520
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2376
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1592
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2448
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 12

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2888
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1448
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1304
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2232
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1376
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2304
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 11

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2816
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1232
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1088
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2088
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1160
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2160
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 10

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2744
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #1016
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #872
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1944
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #944
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #2016
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 9

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2672
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #800
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #656
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1800
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #728
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1872
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 8

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2600
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #584
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #440
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1656
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #512
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1728
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 7

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2528
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #368
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #224
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1512
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #296
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1584
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 6

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2456
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #152
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #8
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1368
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #80
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1440
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 5

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2384
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #4032
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #3888
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1224
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #3960
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1296
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 4

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2312
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #3816
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #3672
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1080
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #3744
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1152
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 3

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2240
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #3600
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #3456
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #936
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #3528
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1008
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 2

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #1, lsl #12
        add     x2, x2, #2168
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #3384
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #3240
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #792
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #3312
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #864
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 1

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #2952
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3176
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        add     x2, sp, #3168
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3248
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3248
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #3024
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #648
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #3096
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #720
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Entry i = 0

        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3176
        CFI_BL(Lp521_jscalarmul_alt_sqr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3176
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3320
        add     x1, sp, #2808
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3320
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #504
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3320
        CFI_BL(Lp521_jscalarmul_alt_tosat1)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #3392
        add     x1, sp, #2880
        add     x2, sp, #1, lsl #12
        add     x2, x2, #3392
        CFI_BL(Lp521_jscalarmul_alt_mul)
        add     x0, sp, #576
        add     x1, sp, #1, lsl #12
        add     x1, x1, #3392
        CFI_BL(Lp521_jscalarmul_alt_tosat1)

// Add the recoding constant sum_i(16 * 32^i) to the scalar to allow signed
// digits. The digits of the constant, in lowest-to-highest order, are as
// follows; they are generated dynamically since none is a simple ARM load.
//
// 0x0842108421084210
// 0x1084210842108421
// 0x2108421084210842
// 0x4210842108421084
// 0x8421084210842108
// 0x0842108421084210
// 0x1084210842108421
// 0x2108421084210842
// 0x0000000000000084

        ldp     x0, x1, [scalarb]
        ldp     x2, x3, [scalarb+16]
        ldp     x4, x5, [scalarb+32]
        ldp     x6, x7, [scalarb+48]
        ldr     x8, [scalarb+64]

        movbig(x10, #0x1084, #0x2108, #0x4210, #0x8421)
        adds    x0, x0, x10, lsr #1
        adcs    x1, x1, x10
        lsl     x10, x10, #1
        adcs    x2, x2, x10
        lsl     x10, x10, #1
        adcs    x3, x3, x10
        lsl     x10, x10, #1
        adcs    x4, x4, x10
        lsr     x11, x10, #4
        adcs    x5, x5, x11
        lsr     x10, x10, #3
        adcs    x6, x6, x10
        lsl     x10, x10, #1
        adcs    x7, x7, x10
        lsl     x10, x10, #1
        and     x10, x10, #0xFF
        adc     x8, x8, x10

// Because of the initial reduction the top bitfield (>= bits 520) is <= 1,
// i.e. just a single bit. Record that in "bf", then shift the whole
// scalar left 56 bits to align the top of the next bitfield with the MSB
// (bits 571..575).

        lsr     bf, x8, #8
        extr    x8, x8, x7, #8
        extr    x7, x7, x6, #8
        extr    x6, x6, x5, #8
        extr    x5, x5, x4, #8
        extr    x4, x4, x3, #8
        extr    x3, x3, x2, #8
        extr    x2, x2, x1, #8
        extr    x1, x1, x0, #8
        lsl     x0, x0, #56
        stp     x0, x1, [scalarb]
        stp     x2, x3, [scalarb+16]
        stp     x4, x5, [scalarb+32]
        stp     x6, x7, [scalarb+48]
        str     x8, [scalarb+64]

// According to the top bit, initialize the accumulator to P or 0. This top
// digit, uniquely, is not recoded so there is no sign adjustment to make.
// We only really need to adjust the z coordinate to zero, but do all three.

        add     tabup, sp, #2808
        cmp     bf, xzr

        ldp     x0, x1, [tabup]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc]
        ldp     x0, x1, [tabup, #16]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+16]
        ldp     x0, x1, [tabup, #32]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+32]
        ldp     x0, x1, [tabup, #48]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+48]
        ldp     x0, x1, [tabup, #64]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+64]
        ldp     x0, x1, [tabup, #80]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+80]
        ldp     x0, x1, [tabup, #96]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+96]
        ldp     x0, x1, [tabup, #112]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+112]
        ldp     x0, x1, [tabup, #128]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+128]
        ldp     x0, x1, [tabup, #144]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+144]
        ldp     x0, x1, [tabup, #160]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+160]
        ldp     x0, x1, [tabup, #176]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+176]
        ldp     x0, x1, [tabup, #192]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [acc+192]
        ldr     x0, [tabup, #208]
        csel    x0, x0, xzr, ne
        str     x0, [acc+208]

// Main loop over size-5 bitfields: double 5 times then add signed digit
// At each stage we shift the scalar left by 5 bits so we can simply pick
// the top 5 bits as the bitfield, saving some fiddle over indexing. The
// table entry for each digit is selected one step ahead: for the first
// digit before the loop, and for each later one by the vector unit inside
// the mixed addition for the digit before it.

        mov     j, #520

// Choose the bitfield and adjust it to sign and magnitude

        ldp     x0, x1, [scalarb]
        ldp     x2, x3, [scalarb+16]
        ldp     x4, x5, [scalarb+32]
        ldp     x6, x7, [scalarb+48]
        ldr     x8, [scalarb+64]
        lsr     bf, x8, #59
        extr    x8, x8, x7, #59
        extr    x7, x7, x6, #59
        extr    x6, x6, x5, #59
        extr    x5, x5, x4, #59
        extr    x4, x4, x3, #59
        extr    x3, x3, x2, #59
        extr    x2, x2, x1, #59
        extr    x1, x1, x0, #59
        lsl     x0, x0, #5
        stp     x0, x1, [scalarb]
        stp     x2, x3, [scalarb+16]
        stp     x4, x5, [scalarb+32]
        stp     x6, x7, [scalarb+48]
        str     x8, [scalarb+64]

        subs    bf, bf, #16
        csetm   sgn, lo                 // sgn = sign of digit (1 = negative)
        cneg    bf, bf, lo              // bf = absolute value of digit

// Conditionally select the affine table entry i * P (i = |digit|) in
// constant time; digit 0 leaves (0, 0), i.e. the point at infinity

        mov     x0, xzr
        mov     x1, xzr
        mov     x2, xzr
        mov     x3, xzr
        mov     x4, xzr
        mov     x5, xzr
        mov     x6, xzr
        mov     x7, xzr
        mov     x8, xzr
        add     tabup, sp, #504
        selectaff(1)
        selectaff(2)
        selectaff(3)
        selectaff(4)
        selectaff(5)
        selectaff(6)
        selectaff(7)
        selectaff(8)
        selectaff(9)
        selectaff(10)
        selectaff(11)
        selectaff(12)
        selectaff(13)
        selectaff(14)
        selectaff(15)
        selectaff(16)
        stp     x0, x1, [tabent]
        stp     x2, x3, [tabent+16]
        stp     x4, x5, [tabent+32]
        stp     x6, x7, [tabent+48]
        str     x8, [tabent+64]

        mov     x0, xzr
        mov     x1, xzr
        mov     x2, xzr
        mov     x3, xzr
        mov     x4, xzr
        mov     x5, xzr
        mov     x6, xzr
        mov     x7, xzr
        mov     x8, xzr
        add     tabup, sp, #576
        selectaff(1)
        selectaff(2)
        selectaff(3)
        selectaff(4)
        selectaff(5)
        selectaff(6)
        selectaff(7)
        selectaff(8)
        selectaff(9)
        selectaff(10)
        selectaff(11)
        selectaff(12)
        selectaff(13)
        selectaff(14)
        selectaff(15)
        selectaff(16)

// Store it to "tabent" with the y coordinate optionally negated.
// This is done carefully to give coordinates < p_521 even in
// the case y = 0, which arises only for (0,0) from the digit 0.

        orr     x10, x0, x1
        orr     x11, x2, x3
        orr     x12, x4, x5
        orr     x13, x6, x7
        orr     x10, x10, x11
        orr     x12, x12, x13
        orr     x12, x12, x8
        orr     x10, x10, x12
        cmp     x10, xzr
        csel    sgn, sgn, xzr, ne

        eor     x0, x0, sgn
        eor     x1, x1, sgn
        eor     x2, x2, sgn
        eor     x3, x3, sgn
        eor     x4, x4, sgn
        eor     x5, x5, sgn
        eor     x6, x6, sgn
        eor     x7, x7, sgn
        and     sgn, sgn, #0x1FF
        eor     x8, x8, sgn

        stp     x0, x1, [tabent+NUMSIZE]
        stp     x2, x3, [tabent+NUMSIZE+16]
        stp     x4, x5, [tabent+NUMSIZE+32]
        stp     x6, x7, [tabent+NUMSIZE+48]
        str     x8, [tabent+NUMSIZE+64]

Lp521_jscalarmul_alt_mainloop:
        sub     j, j, #5

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp521_jscalarmul_alt_jdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp521_jscalarmul_alt_jdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp521_jscalarmul_alt_jdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp521_jscalarmul_alt_jdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp521_jscalarmul_alt_jdouble)

// Choose the next bitfield and adjust it to sign and magnitude

        ldp     x0, x1, [scalarb]
        ldp     x2, x3, [scalarb+16]
        ldp     x4, x5, [scalarb+32]
        ldp     x6, x7, [scalarb+48]
        ldr     x8, [scalarb+64]
        lsr     bf, x8, #59
        extr    x8, x8, x7, #59
        extr    x7, x7, x6, #59
        extr    x6, x6, x5, #59
        extr    x5, x5, x4, #59
        extr    x4, x4, x3, #59
        extr    x3, x3, x2, #59
        extr    x2, x2, x1, #59
        extr    x1, x1, x0, #59
        lsl     x0, x0, #5
        stp     x0, x1, [scalarb]
        stp     x2, x3, [scalarb+16]
        stp     x4, x5, [scalarb+32]
        stp     x6, x7, [scalarb+48]
        str     x8, [scalarb+64]

        subs    bf, bf, #16
        csetm   sgn, lo                 // sgn = sign of digit (1 = negative)
        cneg    bf, bf, lo              // bf = absolute value of digit

// Add "tabent" to the accumulator, the mixed addition also selecting the
// table entry for the new digit into "tabnext" (X3 = tab, V27 = |d| in
// both lanes). The sign of the new digit is kept in x21, which the mixed
// addition preserves.

        mov     x21, sgn
        dup     v27.2d, bf
        add     x3, tab
        add     x0, acc
        add     x1, acc
        add     x2, tabent
        CFI_BL(Lp521_jscalarmul_alt_jmixadd)

// Copy the x coordinate of the new entry from "tabnext" to "tabent" and
// load its y coordinate

        add     x9, sp, #4096
        add     x9, x9, #3544
        ldp     x0, x1, [x9]
        ldp     x2, x3, [x9, #16]
        ldp     x4, x5, [x9, #32]
        ldp     x6, x7, [x9, #48]
        ldr     x8, [x9, #64]
        stp     x0, x1, [tabent]
        stp     x2, x3, [tabent+16]
        stp     x4, x5, [tabent+32]
        stp     x6, x7, [tabent+48]
        str     x8, [tabent+64]
        ldp     x0, x1, [x9, #72]
        ldp     x2, x3, [x9, #88]
        ldp     x4, x5, [x9, #104]
        ldp     x6, x7, [x9, #120]
        ldr     x8, [x9, #136]
        mov     sgn, x21

// Store it to "tabent" with the y coordinate optionally negated.
// This is done carefully to give coordinates < p_521 even in
// the case y = 0, which arises only for (0,0) from the digit 0.

        orr     x10, x0, x1
        orr     x11, x2, x3
        orr     x12, x4, x5
        orr     x13, x6, x7
        orr     x10, x10, x11
        orr     x12, x12, x13
        orr     x12, x12, x8
        orr     x10, x10, x12
        cmp     x10, xzr
        csel    sgn, sgn, xzr, ne

        eor     x0, x0, sgn
        eor     x1, x1, sgn
        eor     x2, x2, sgn
        eor     x3, x3, sgn
        eor     x4, x4, sgn
        eor     x5, x5, sgn
        eor     x6, x6, sgn
        eor     x7, x7, sgn
        and     sgn, sgn, #0x1FF
        eor     x8, x8, sgn

        stp     x0, x1, [tabent+NUMSIZE]
        stp     x2, x3, [tabent+NUMSIZE+16]
        stp     x4, x5, [tabent+NUMSIZE+32]
        stp     x6, x7, [tabent+NUMSIZE+48]
        str     x8, [tabent+NUMSIZE+64]

        cbnz    j, Lp521_jscalarmul_alt_mainloop

// Convert the accumulator to the reduced saturated output, and force
// z = 0 there if the reduced input point had z = 0

        mov     x0, res
        add     x1, sp, #72
        CFI_BL(Lp521_jscalarmul_alt_tosat)
        add     x1, sp, #2952
        ldp     x2, x3, [x1]
        orr     x2, x2, x3
        ldp     x4, x5, [x1, #16]
        orr     x4, x4, x5
        ldp     x6, x7, [x1, #32]
        orr     x6, x6, x7
        ldp     x8, x9, [x1, #48]
        orr     x8, x8, x9
        ldr     x10, [x1, #64]
        orr     x2, x2, x4
        orr     x6, x6, x8
        orr     x2, x2, x6
        orr     x2, x2, x10
        cmp     x2, xzr
        ldp     x2, x3, [res, #144]
        csel    x2, x2, xzr, ne
        csel    x3, x3, xzr, ne
        stp     x2, x3, [res, #144]
        ldp     x2, x3, [res, #160]
        csel    x2, x2, xzr, ne
        csel    x3, x3, xzr, ne
        stp     x2, x3, [res, #160]
        ldp     x2, x3, [res, #176]
        csel    x2, x2, xzr, ne
        csel    x3, x3, xzr, ne
        stp     x2, x3, [res, #176]
        ldp     x2, x3, [res, #192]
        csel    x2, x2, xzr, ne
        csel    x3, x3, xzr, ne
        stp     x2, x3, [res, #192]
        ldr     x2, [res, #208]
        csel    x2, x2, xzr, ne
        str     x2, [res, #208]

// Restore stack and registers and return

        CFI_INC_SP(NSPACE)
        CFI_POP2(x21,x30)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmul_alt)

// ----------------------------------------------------------------------------
// Local copies of bignum_mod_p521_9 and bignum_mod_n521_9, identical except
// for the labels
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_mod_p521_9)

Lp521_jscalarmul_alt_bignum_mod_p521_9:
        CFI_START
        ldr     x12, [x1, #64]
        lsr     x2, x12, #9
        cmp     xzr, xzr
        ldp     x4, x5, [x1]
        adcs    xzr, x4, x2
        adcs    xzr, x5, xzr
        ldp     x6, x7, [x1, #16]
        and     x3, x6, x7
        adcs    xzr, x3, xzr
        ldp     x8, x9, [x1, #32]
        and     x3, x8, x9
        adcs    xzr, x3, xzr
        ldp     x10, x11, [x1, #48]
        and     x3, x10, x11
        adcs    xzr, x3, xzr
        orr     x3, x12, #0xfffffffffffffe00
        adcs    x3, x3, xzr
        adcs    x4, x4, x2
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        adc     x12, x12, xzr
        and     x12, x12, #0x1ff
        stp     x4, x5, [x0]
        stp     x6, x7, [x0, #16]
        stp     x8, x9, [x0, #32]
        stp     x10, x11, [x0, #48]
        str     x12, [x0, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_mod_p521_9)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_mod_n521_9)

Lp521_jscalarmul_alt_bignum_mod_n521_9:
        CFI_START
        ldr     x14, [x1, #64]
        lsr     x15, x14, #9
        add     x15, x15, #1
        mov     x2, #39927
        movk    x2, #28359, lsl #16
        movk    x2, #18657, lsl #32
        movk    x2, #17552, lsl #48
        mul     x6, x2, x15
        mov     x3, #47185
        movk    x3, #30307, lsl #16
        movk    x3, #13895, lsl #32
        movk    x3, #50250, lsl #48
        mul     x7, x3, x15
        mov     x4, #23087
        movk    x4, #2294, lsl #16
        movk    x4, #65207, lsl #32
        movk    x4, #32819, lsl #48
        mul     x8, x4, x15
        mov     x5, #27028
        movk    x5, #16592, lsl #16
        movk    x5, #30844, lsl #32
        movk    x5, #44665, lsl #48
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
        orr     x14, x14, #0xfffffffffffffe00
        adcs    x14, x14, xzr
        csetm   x15, lo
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
        and     x14, x14, #0x1ff
        stp     x6, x7, [x0]
        stp     x8, x9, [x0, #16]
        stp     x10, x11, [x0, #32]
        stp     x12, x13, [x0, #48]
        str     x14, [x0, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_mod_n521_9)

// ----------------------------------------------------------------------------
// Local subroutines for the point and field operations in radix 2^58. A field
// element is 9 words (limbs) x_0, ..., x_8 with value x_0 + 2^58 * x_1 + ...
// + 2^464 * x_8, each limb of about 58 bits (57 for x_8), not necessarily
// fully reduced, and a point in Jacobian form is 27 words (x,y,z). The point
// operations are straight-line code generated in the same way as
// p521_jdouble_alt, p521_jadd_alt and p521_jmixadd_alt (see there for the
// techniques used), but working in radix 2^58 throughout, except that the
// doubling and the mixed addition do some squarings in radix 2^29 in the
// vector unit (see their comments). Each of these local subroutines starts
// at a 64-byte boundary.
// ----------------------------------------------------------------------------

// Point doubling p3 := 2 * p1 with p1 and p3 in radix 2^58 Jacobian form.
// This is a hybrid of scalar and vector (NEON) code: the squarings of z1
// and y1, and then the squarings of their results, are done in pairs, one
// in each 64-bit lane of the vector unit, in radix 2^29 with 32 x 32 -> 64
// bit multiplications, the second pair from the radix-2^29 form of the
// results of the first, interleaved with the scalar code for the other
// field operations. All reads of p1 come before the first write to p3, so
// p3 may overlap p1 arbitrarily, in particular p3 = p1 is allowed.
// Standard ARM ABI: X0 = p3, X1 = p1.
//
// The field operations, all mod p_521, which the code interleaves:
//
//   delta = z1^2 and gamma = y1^2 (vector pair)
//   xx = x1^2
//   zz = (y1 + z1)^2
//   dd = delta^2 and y4 = gamma^2 (vector pair)
//   pp = (x1 + gamma)^2
//   z3 = zz - gamma - delta
//   alpha = 3 * (xx - dd) = 3 * (x1 - delta) * (x1 + delta)
//   u = pp - xx - y4 = 2 * x1 * gamma
//   x3 = alpha^2 - 4 * u
//   y3 = alpha * (2 * u - x3) - 8 * y4

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_jdouble)

        .balign 64
Lp521_jscalarmul_alt_jdouble:
        CFI_START

// Save registers and make room on the stack for temporaries

        CFI_PUSH2N(x19,x20,160)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_STACKSAVE2X(x29,x30,80,88)
        CFI_STACKSAVE2X(d8,d9,96,104)
        CFI_STACKSAVE2X(d10,d11,112,120)
        CFI_STACKSAVE2X(d12,d13,128,136)
        CFI_STACKSAVE2X(d14,d15,144,152)
        CFI_DEC_SP(992)

        movi    v0.2d, #0xffffffff
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x10, [x1, #64]
        ushr    v0.2d, v0.2d, #3
        movi    v1.2d, #0xffffffff
        ushr    v1.2d, v1.2d, #4
        ldp     q2, q3, [x1, #144]
        ldp     q4, q5, [x1, #176]
        ldr     d6, [x1, #208]
        ldur    q7, [x1, #72]
        ldur    q8, [x1, #88]
        ldur    q9, [x1, #104]
        ldur    q10, [x1, #120]
        ldr     d11, [x1, #136]
        lsl     x11, x3, #1
        lsl     x12, x4, #1
        lsl     x13, x5, #1
        lsl     x14, x6, #1
        lsl     x15, x7, #1
        lsl     x16, x8, #1
        lsl     x17, x9, #1
        lsl     x19, x10, #1
        mul     x20, x2, x2
        umulh   x21, x2, x2
        mul     x22, x11, x19
        umulh   x23, x11, x19
        trn1    v12.2d, v2.2d, v7.2d
        trn2    v2.2d, v2.2d, v7.2d
        adds    x20, x20, x22
        trn1    v7.2d, v3.2d, v8.2d
        trn2    v3.2d, v3.2d, v8.2d
        trn1    v8.2d, v4.2d, v9.2d
        trn2    v4.2d, v4.2d, v9.2d
        adc     x21, x21, x23
        mul     x22, x12, x17
        umulh   x23, x12, x17
        adds    x20, x20, x22
        trn1    v9.2d, v5.2d, v10.2d
        trn2    v5.2d, v5.2d, v10.2d
        trn1    v6.2d, v6.2d, v11.2d
        and     v10.16b, v12.16b, v0.16b
        adc     x21, x21, x23
        mul     x22, x13, x16
        umulh   x23, x13, x16
        adds    x20, x20, x22
        ushr    v11.2d, v12.2d, #29
        adc     x21, x21, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        adds    x20, x20, x22
        adc     x21, x21, x23
        and     x22, x20, #0x3ffffffffffffff
        lsr     x20, x20, #58
        uzp1    v10.4s, v10.4s, v11.4s
        and     v11.16b, v2.16b, v0.16b
        ushr    v2.2d, v2.2d, #29
        uzp1    v2.4s, v11.4s, v2.4s
        and     v11.16b, v7.16b, v0.16b
        ushr    v7.2d, v7.2d, #29
        orr     x20, x20, x21, lsl #6
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x23, x2, x11
        umulh   x11, x2, x11
        adds    x21, x21, x23
        uzp1    v7.4s, v11.4s, v7.4s
        and     v11.16b, v3.16b, v0.16b
        ushr    v3.2d, v3.2d, #29
        uzp1    v3.4s, v11.4s, v3.4s
        and     v11.16b, v8.16b, v0.16b
        ushr    v8.2d, v8.2d, #29
        adc     x7, x7, x11
        mul     x11, x12, x19
        umulh   x23, x12, x19
        adds    x11, x21, x11
        uzp1    v8.4s, v11.4s, v8.4s
        and     v11.16b, v4.16b, v0.16b
        ushr    v4.2d, v4.2d, #29
        adc     x7, x7, x23
        mul     x21, x13, x17
        umulh   x23, x13, x17
        adds    x11, x11, x21
        uzp1    v4.4s, v11.4s, v4.4s
        and     v11.16b, v9.16b, v0.16b
        ushr    v9.2d, v9.2d, #29
        adc     x7, x7, x23
        mul     x21, x14, x16
        umulh   x23, x14, x16
        adds    x11, x11, x21
        uzp1    v9.4s, v11.4s, v9.4s
        and     v11.16b, v5.16b, v0.16b
        ushr    v5.2d, v5.2d, #29
        uzp1    v5.4s, v11.4s, v5.4s
        and     v11.16b, v6.16b, v0.16b
        ushr    v6.2d, v6.2d, #29
        uzp1    v6.4s, v11.4s, v6.4s
        adc     x7, x7, x23
        adds    x11, x11, x20
        adc     x7, x7, xzr
        and     x20, x11, #0x3ffffffffffffff
        lsr     x11, x11, #58
        ext     v11.16b, v6.16b, v10.16b, #8
        ext     v12.16b, v10.16b, v2.16b, #8
        ext     v13.16b, v2.16b, v7.16b, #8
        ext     v14.16b, v7.16b, v3.16b, #8
        ext     v15.16b, v3.16b, v8.16b, #8
        ext     v16.16b, v8.16b, v4.16b, #8
        ext     v17.16b, v4.16b, v9.16b, #8
        ext     v18.16b, v9.16b, v5.16b, #8
        ext     v19.16b, v5.16b, v6.16b, #8
        umull   v20.2d, v10.2s, v10.2s
        umull2  v21.2d, v10.4s, v10.4s
        shl     v22.4s, v10.4s, #1
        orr     x7, x11, x7, lsl #6
        mul     x11, x3, x3
        umulh   x21, x3, x3
        mul     x23, x2, x12
        umulh   x24, x2, x12
        umull   v23.2d, v22.2s, v12.2s
        adds    x11, x11, x23
        umlal   v21.2d, v22.2s, v2.2s
        umull   v24.2d, v22.2s, v13.2s
        umull   v25.2d, v22.2s, v7.2s
        adc     x21, x21, x24
        mul     x23, x13, x19
        umulh   x24, x13, x19
        adds    x11, x11, x23
        umull   v26.2d, v22.2s, v14.2s
        umull   v27.2d, v22.2s, v3.2s
        adc     x21, x21, x24
        mul     x23, x14, x17
        umulh   x24, x14, x17
        adds    x11, x11, x23
        umull   v28.2d, v22.2s, v15.2s
        umull   v29.2d, v22.2s, v8.2s
        adc     x21, x21, x24
        mul     x23, x15, x16
        umulh   x24, x15, x16
        adds    x11, x11, x23
        umlal2  v24.2d, v22.4s, v12.4s
        adc     x21, x21, x24
        adds    x7, x11, x7
        umlal2  v25.2d, v22.4s, v2.4s
        adc     x11, x21, xzr
        and     x21, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        umlal2  v26.2d, v22.4s, v13.4s
        umlal2  v27.2d, v22.4s, v7.4s
        orr     x7, x7, x11, lsl #6
        mul     x11, x8, x16
        umulh   x8, x8, x16
        mul     x23, x2, x13
        umulh   x24, x2, x13
        adds    x11, x11, x23
        umlal2  v28.2d, v22.4s, v14.4s
        umlal2  v29.2d, v22.4s, v3.4s
        shl     v12.4s, v10.4s, #2
        adc     x8, x8, x24
        mul     x23, x3, x12
        umulh   x12, x3, x12
        adds    x11, x11, x23
        umlal2  v20.2d, v12.4s, v6.4s
        umlal   v25.2d, v2.2s, v2.2s
        adc     x8, x8, x12
        mul     x12, x14, x19
        umulh   x23, x14, x19
        adds    x11, x11, x12
        umlal2  v27.2d, v2.4s, v2.4s
        shl     v12.4s, v2.4s, #1
        umlal   v26.2d, v12.2s, v13.2s
        adc     x8, x8, x23
        mul     x12, x15, x17
        umulh   x23, x15, x17
        adds    x11, x11, x12
        umlal   v27.2d, v12.2s, v7.2s
        umlal   v28.2d, v12.2s, v14.2s
        adc     x8, x8, x23
        adds    x7, x11, x7
        umlal   v29.2d, v12.2s, v3.2s
        umlal2  v28.2d, v12.4s, v13.4s
        adc     x8, x8, xzr
        and     x11, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        umlal2  v29.2d, v12.4s, v7.4s
        shl     v12.4s, v2.4s, #2
        umlal   v20.2d, v12.2s, v6.2s
        orr     x7, x7, x8, lsl #6
        stp     x21, x11, [sp, #160]
        mul     x8, x4, x4
        umulh   x11, x4, x4
        mul     x12, x2, x14
        umulh   x21, x2, x14
        adds    x8, x8, x12
        umlal   v23.2d, v12.2s, v11.2s
        umlal2  v20.2d, v12.4s, v5.4s
        umlal2  v23.2d, v12.4s, v19.4s
        umlal2  v21.2d, v12.4s, v6.4s
        adc     x11, x11, x21
        mul     x12, x3, x13
        umulh   x21, x3, x13
        adds    x8, x8, x12
        umlal   v29.2d, v7.2s, v7.2s
        shl     v12.4s, v7.4s, #2
        umlal   v20.2d, v12.2s, v5.2s
        adc     x11, x11, x21
        mul     x12, x15, x19
        umulh   x21, x15, x19
        adds    x8, x8, x12
        umlal   v23.2d, v12.2s, v19.2s
        umlal   v21.2d, v12.2s, v6.2s
        adc     x11, x11, x21
        mul     x12, x16, x17
        umulh   x21, x16, x17
        adds    x8, x8, x12
        umlal   v24.2d, v12.2s, v11.2s
        umlal2  v20.2d, v12.4s, v9.4s
        adc     x11, x11, x21
        adds    x7, x8, x7
        umlal2  v23.2d, v12.4s, v18.4s
        umlal2  v21.2d, v12.4s, v5.4s
        adc     x8, x11, xzr
        and     x11, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        umlal2  v24.2d, v12.4s, v19.4s
        umlal2  v25.2d, v12.4s, v6.4s
        shl     v12.4s, v3.4s, #2
        orr     x7, x7, x8, lsl #6
        mul     x8, x9, x17
        umulh   x9, x9, x17
        mul     x12, x2, x15
        umulh   x21, x2, x15
        adds    x8, x8, x12
        umlal   v20.2d, v12.2s, v9.2s
        umlal   v23.2d, v12.2s, v18.2s
        adc     x9, x9, x21
        mul     x12, x3, x14
        umulh   x21, x3, x14
        adds    x8, x8, x12
        umlal   v21.2d, v12.2s, v5.2s
        umlal   v24.2d, v12.2s, v19.2s
        adc     x9, x9, x21
        mul     x12, x4, x13
        umulh   x13, x4, x13
        adds    x8, x8, x12
        umlal   v25.2d, v12.2s, v6.2s
        umlal   v26.2d, v12.2s, v11.2s
        adc     x9, x9, x13
        mul     x12, x16, x19
        umulh   x13, x16, x19
        adds    x8, x8, x12
        umlal2  v20.2d, v12.4s, v4.4s
        umlal2  v23.2d, v12.4s, v17.4s
        adc     x9, x9, x13
        adds    x7, x8, x7
        umlal2  v21.2d, v12.4s, v9.4s
        umlal2  v24.2d, v12.4s, v18.4s
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        umlal2  v25.2d, v12.4s, v5.4s
        umlal2  v26.2d, v12.4s, v19.4s
        orr     x7, x7, x8, lsl #6
        stp     x11, x9, [sp, #176]
        mul     x8, x5, x5
        umulh   x9, x5, x5
        mul     x11, x2, x16
        umulh   x12, x2, x16
        adds    x8, x8, x11
        umlal2  v27.2d, v12.4s, v6.4s
        shl     v12.4s, v8.4s, #1
        umlal2  v20.2d, v12.4s, v8.4s
        shl     v12.4s, v8.4s, #2
        adc     x9, x9, x12
        mul     x11, x3, x15
        umulh   x12, x3, x15
        adds    x8, x8, x11
        umlal   v20.2d, v12.2s, v4.2s
        umlal   v23.2d, v12.2s, v17.2s
        adc     x9, x9, x12
        mul     x11, x4, x14
        umulh   x12, x4, x14
        adds    x8, x8, x11
        umlal   v21.2d, v12.2s, v9.2s
        umlal   v24.2d, v12.2s, v18.2s
        adc     x9, x9, x12
        mul     x11, x17, x19
        umulh   x12, x17, x19
        adds    x8, x8, x11
        umlal   v25.2d, v12.2s, v5.2s
        umlal   v26.2d, v12.2s, v19.2s
        adc     x9, x9, x12
        adds    x7, x8, x7
        umlal   v27.2d, v12.2s, v6.2s
        umlal   v28.2d, v12.2s, v11.2s
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        umlal2  v23.2d, v12.4s, v16.4s
        umlal2  v21.2d, v12.4s, v4.4s
        orr     x7, x7, x8, lsl #6
        mul     x8, x10, x19
        umulh   x10, x10, x19
        mul     x11, x2, x17
        umulh   x12, x2, x17
        adds    x8, x8, x11
        umlal2  v24.2d, v12.4s, v17.4s
        umlal2  v25.2d, v12.4s, v9.4s
        adc     x10, x10, x12
        mul     x11, x3, x16
        umulh   x12, x3, x16
        adds    x8, x8, x11
        umlal2  v26.2d, v12.4s, v18.4s
        umlal2  v27.2d, v12.4s, v5.4s
        adc     x10, x10, x12
        mul     x11, x4, x15
        umulh   x12, x4, x15
        adds    x8, x8, x11
        umlal2  v28.2d, v12.4s, v19.4s
        umlal2  v29.2d, v12.4s, v6.4s
        shl     v12.4s, v4.4s, #1
        adc     x10, x10, x12
        mul     x11, x5, x14
        umulh   x12, x5, x14
        adds    x8, x8, x11
        umlal   v21.2d, v12.2s, v4.2s
        umlal2  v25.2d, v12.4s, v4.4s
        shl     v12.4s, v4.4s, #2
        adc     x10, x10, x12
        adds    x7, x8, x7
        umlal   v24.2d, v12.2s, v17.2s
        umlal   v25.2d, v12.2s, v9.2s
        adc     x8, x10, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        umlal   v26.2d, v12.2s, v18.2s
        umlal   v27.2d, v12.2s, v5.2s
        orr     x7, x7, x8, lsl #6
        stp     x9, x10, [sp, #192]
        mul     x8, x6, x6
        umulh   x6, x6, x6
        mul     x9, x2, x19
        umulh   x2, x2, x19
        adds    x8, x8, x9
        umlal   v28.2d, v12.2s, v19.2s
        umlal   v29.2d, v12.2s, v6.2s
        umlal2  v26.2d, v12.4s, v17.4s
        umlal2  v27.2d, v12.4s, v9.4s
        adc     x2, x6, x2
        mul     x6, x3, x17
        umulh   x3, x3, x17
        adds    x6, x8, x6
        umlal2  v28.2d, v12.4s, v18.4s
        umlal2  v29.2d, v12.4s, v5.4s
        shl     v12.4s, v9.4s, #1
        adc     x2, x2, x3
        mul     x3, x4, x16
        umulh   x4, x4, x16
        adds    x3, x6, x3
        umlal   v27.2d, v12.2s, v9.2s
        umlal2  v29.2d, v12.4s, v9.4s
        shl     v12.4s, v9.4s, #2
        adc     x2, x2, x4
        mul     x4, x5, x15
        umulh   x5, x5, x15
        adds    x3, x3, x4
        umlal   v28.2d, v12.2s, v18.2s
        umlal   v29.2d, v12.2s, v5.2s
        stp     q20, q23, [sp, #848]
        stp     q21, q24, [sp, #880]
        adc     x2, x2, x5
        adds    x3, x3, x7
        stp     q25, q26, [sp, #912]
        adc     x2, x2, xzr
        and     x4, x3, #0x1ffffffffffffff
        lsr     x3, x3, #57
        orr     x2, x3, x2, lsl #7
        add     x2, x22, x2
        stp     q27, q28, [sp, #944]
        str     q29, [sp, #976]
        shl     v10.4s, v10.4s, #1
        umull   v12.2d, v10.2s, v16.2s
        umull   v13.2d, v10.2s, v4.2s
        umull   v20.2d, v10.2s, v17.2s
        umull   v21.2d, v10.2s, v9.2s
        umull   v22.2d, v10.2s, v18.2s
        umull   v23.2d, v10.2s, v5.2s
        umull   v24.2d, v10.2s, v19.2s
        umull   v25.2d, v10.2s, v6.2s
        and     x3, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        umull   v26.2d, v10.2s, v11.2s
        umlal2  v12.2d, v10.4s, v15.4s
        add     x2, x20, x2
        umlal2  v13.2d, v10.4s, v8.4s
        umlal2  v20.2d, v10.4s, v16.4s
        stp     x3, x2, [sp, #144]
        str     x4, [sp, #208]
        ldp     x2, x3, [x1, #72]
        ldp     x4, x5, [x1, #88]
        ldp     x6, x7, [x1, #104]
        ldp     x8, x9, [x1, #120]
        ldr     x10, [x1, #136]
        ldp     x11, x12, [x1, #144]
        ldp     x13, x14, [x1, #160]
        ldp     x15, x16, [x1, #176]
        ldp     x17, x19, [x1, #192]
        ldr     x20, [x1, #208]
        umlal2  v21.2d, v10.4s, v4.4s
        umlal2  v22.2d, v10.4s, v17.4s
        umlal2  v23.2d, v10.4s, v9.4s
        umlal2  v24.2d, v10.4s, v18.4s
        add     x2, x2, x11
        add     x3, x3, x12
        umlal2  v25.2d, v10.4s, v5.4s
        umlal2  v26.2d, v10.4s, v19.4s
        shl     v2.4s, v2.4s, #1
        add     x4, x4, x13
        add     x5, x5, x14
        add     x6, x6, x15
        add     x7, x7, x16
        add     x8, x8, x17
        add     x9, x9, x19
        umlal   v12.2d, v2.2s, v15.2s
        umlal   v13.2d, v2.2s, v8.2s
        add     x10, x10, x20
        lsl     x11, x3, #1
        lsl     x12, x4, #1
        lsl     x13, x5, #1
        lsl     x14, x6, #1
        lsl     x15, x7, #1
        umlal   v20.2d, v2.2s, v16.2s
        umlal   v21.2d, v2.2s, v4.2s
        lsl     x16, x8, #1
        lsl     x17, x9, #1
        lsl     x19, x10, #1
        mul     x20, x2, x2
        umulh   x21, x2, x2
        umlal   v22.2d, v2.2s, v17.2s
        umlal   v23.2d, v2.2s, v9.2s
        mul     x22, x11, x19
        umulh   x23, x11, x19
        umlal   v24.2d, v2.2s, v18.2s
        umlal   v25.2d, v2.2s, v5.2s
        umlal   v26.2d, v2.2s, v19.2s
        umlal2  v12.2d, v2.4s, v14.4s
        adds    x20, x20, x22
        umlal2  v13.2d, v2.4s, v3.4s
        umlal2  v20.2d, v2.4s, v15.4s
        adc     x21, x21, x23
        mul     x22, x12, x17
        umulh   x23, x12, x17
        adds    x20, x20, x22
        umlal2  v21.2d, v2.4s, v8.4s
        umlal2  v22.2d, v2.4s, v16.4s
        adc     x21, x21, x23
        mul     x22, x13, x16
        umulh   x23, x13, x16
        adds    x20, x20, x22
        umlal2  v23.2d, v2.4s, v4.4s
        umlal2  v24.2d, v2.4s, v17.4s
        adc     x21, x21, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        adds    x20, x20, x22
        umlal2  v25.2d, v2.4s, v9.4s
        umlal2  v26.2d, v2.4s, v18.4s
        adc     x21, x21, x23
        and     x22, x20, #0x3ffffffffffffff
        lsr     x20, x20, #58
        umlal2  v13.2d, v7.4s, v7.4s
        shl     v2.4s, v7.4s, #1
        umlal   v12.2d, v2.2s, v14.2s
        orr     x20, x20, x21, lsl #6
        lsr     x21, x21, #58
        mul     x23, x7, x15
        umulh   x7, x7, x15
        mul     x24, x2, x11
        umulh   x11, x2, x11
        adds    x23, x23, x24
        umlal   v13.2d, v2.2s, v3.2s
        umlal   v20.2d, v2.2s, v15.2s
        adc     x7, x7, x11
        mul     x11, x12, x19
        umulh   x24, x12, x19
        adds    x11, x23, x11
        umlal   v21.2d, v2.2s, v8.2s
        umlal   v22.2d, v2.2s, v16.2s
        adc     x7, x7, x24
        mul     x23, x13, x17
        umulh   x24, x13, x17
        adds    x11, x11, x23
        umlal   v23.2d, v2.2s, v4.2s
        umlal   v24.2d, v2.2s, v17.2s
        adc     x7, x7, x24
        mul     x23, x14, x16
        umulh   x24, x14, x16
        adds    x11, x11, x23
        umlal   v25.2d, v2.2s, v9.2s
        umlal   v26.2d, v2.2s, v18.2s
        adc     x7, x7, x24
        adds    x11, x11, x20
        umlal2  v20.2d, v2.4s, v14.4s
        umlal2  v21.2d, v2.4s, v3.4s
        adc     x7, x7, x21
        and     x20, x11, #0x3ffffffffffffff
        lsr     x11, x11, #58
        umlal2  v22.2d, v2.4s, v15.4s
        umlal2  v23.2d, v2.4s, v8.4s
        orr     x11, x11, x7, lsl #6
        lsr     x7, x7, #58
        mul     x21, x3, x3
        umulh   x23, x3, x3
        mul     x24, x2, x12
        umulh   x25, x2, x12
        adds    x21, x21, x24
        adc     x23, x23, x25
        mul     x24, x13, x19
        umulh   x25, x13, x19
        adds    x21, x21, x24
        umlal2  v24.2d, v2.4s, v16.4s
        umlal2  v25.2d, v2.4s, v4.4s
        adc     x23, x23, x25
        mul     x24, x14, x17
        umulh   x25, x14, x17
        adds    x21, x21, x24
        umlal2  v26.2d, v2.4s, v17.4s
        umlal   v21.2d, v3.2s, v3.2s
        adc     x23, x23, x25
        mul     x24, x15, x16
        umulh   x25, x15, x16
        adds    x21, x21, x24
        umlal2  v23.2d, v3.4s, v3.4s
        shl     v2.4s, v3.4s, #1
        umlal   v22.2d, v2.2s, v15.2s
        adc     x23, x23, x25
        adds    x11, x21, x11
        umlal   v23.2d, v2.2s, v8.2s
        umlal   v24.2d, v2.2s, v16.2s
        adc     x7, x23, x7
        and     x21, x11, #0x3ffffffffffffff
        lsr     x11, x11, #58
        umlal   v25.2d, v2.2s, v4.2s
        umlal   v26.2d, v2.2s, v17.2s
        orr     x11, x11, x7, lsl #6
        lsr     x7, x7, #58
        mul     x23, x8, x16
        umulh   x8, x8, x16
        mul     x24, x2, x13
        umulh   x25, x2, x13
        adds    x23, x23, x24
        umlal2  v24.2d, v2.4s, v15.4s
        umlal2  v25.2d, v2.4s, v8.4s
        adc     x8, x8, x25
        mul     x24, x3, x12
        umulh   x12, x3, x12
        adds    x23, x23, x24
        umlal2  v26.2d, v2.4s, v16.4s
        umlal   v25.2d, v8.2s, v8.2s
        shl     v2.4s, v8.4s, #1
        adc     x8, x8, x12
        mul     x12, x14, x19
        umulh   x24, x14, x19
        adds    x12, x23, x12
        umlal   v26.2d, v2.2s, v16.2s
        shl     v2.4s, v4.4s, #2
        umlal   v12.2d, v2.2s, v11.2s
        adc     x8, x8, x24
        mul     x23, x15, x17
        umulh   x24, x15, x17
        adds    x12, x12, x23
        umlal2  v12.2d, v2.4s, v19.4s
        umlal2  v13.2d, v2.4s, v6.4s
        shl     v2.4s, v9.4s, #2
        adc     x8, x8, x24
        adds    x11, x12, x11
        umlal   v12.2d, v2.2s, v19.2s
        umlal   v13.2d, v2.2s, v6.2s
        adc     x7, x8, x7
        and     x8, x11, #0x3ffffffffffffff
        lsr     x11, x11, #58
        umlal   v20.2d, v2.2s, v11.2s
        umlal2  v12.2d, v2.4s, v18.4s
        orr     x11, x11, x7, lsl #6
        lsr     x7, x7, #58
        add     x12, sp, #768
        stp     x21, x8, [x12, #16]
        mul     x8, x4, x4
        umulh   x12, x4, x4
        mul     x21, x2, x14
        umulh   x23, x2, x14
        umlal2  v13.2d, v2.4s, v5.4s
        umlal2  v20.2d, v2.4s, v19.4s
        adds    x8, x8, x21
        umlal2  v21.2d, v2.4s, v6.4s
        shl     v2.4s, v5.4s, #1
        umlal   v13.2d, v2.2s, v5.2s
        adc     x12, x12, x23
        mul     x21, x3, x13
        umulh   x23, x3, x13
        adds    x8, x8, x21
        umlal2  v21.2d, v2.4s, v5.4s
        shl     v2.4s, v5.4s, #2
        umlal   v20.2d, v2.2s, v19.2s
        adc     x12, x12, x23
        mul     x21, x15, x19
        umulh   x23, x15, x19
        adds    x8, x8, x21
        umlal   v21.2d, v2.2s, v6.2s
        umlal   v22.2d, v2.2s, v11.2s
        adc     x12, x12, x23
        mul     x21, x16, x17
        umulh   x23, x16, x17
        adds    x8, x8, x21
        umlal2  v22.2d, v2.4s, v19.4s
        umlal2  v23.2d, v2.4s, v6.4s
        shl     v2.4s, v6.4s, #1
        adc     x12, x12, x23
        adds    x8, x8, x11
        umlal   v23.2d, v2.2s, v6.2s
        umlal2  v25.2d, v2.4s, v6.4s
        shl     v2.4s, v6.4s, #2
        adc     x7, x12, x7
        and     x11, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        umlal   v24.2d, v2.2s, v11.2s
        ldp     q2, q3, [sp, #848]
        ldp     q4, q5, [sp, #880]
        ldp     q6, q7, [sp, #912]
        ldp     q8, q9, [sp, #944]
        ldr     q10, [sp, #976]
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        mul     x12, x9, x17
        umulh   x9, x9, x17
        mul     x21, x2, x15
        umulh   x23, x2, x15
        adds    x12, x12, x21
        and     v11.16b, v2.16b, v0.16b
        and     v14.16b, v3.16b, v0.16b
        adc     x9, x9, x23
        mul     x21, x3, x14
        umulh   x23, x3, x14
        adds    x12, x12, x21
        adc     x9, x9, x23
        mul     x21, x4, x13
        umulh   x13, x4, x13
        adds    x12, x12, x21
        usra    v14.2d, v2.2d, #29
        and     v2.16b, v4.16b, v0.16b
        usra    v2.2d, v3.2d, #29
        and     v3.16b, v5.16b, v0.16b
        adc     x9, x9, x13
        mul     x13, x16, x19
        umulh   x21, x16, x19
        adds    x12, x12, x13
        usra    v3.2d, v4.2d, #29
        and     v4.16b, v6.16b, v0.16b
        usra    v4.2d, v5.2d, #29
        and     v5.16b, v7.16b, v0.16b
        adc     x9, x9, x21
        adds    x8, x12, x8
        usra    v5.2d, v6.2d, #29
        and     v6.16b, v8.16b, v0.16b
        usra    v6.2d, v7.2d, #29
        and     v7.16b, v9.16b, v0.16b
        adc     x7, x9, x7
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        usra    v7.2d, v8.2d, #29
        and     v8.16b, v10.16b, v0.16b
        usra    v8.2d, v9.2d, #29
        and     v9.16b, v12.16b, v0.16b
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        add     x12, sp, #768
        stp     x11, x9, [x12, #32]
        mul     x9, x5, x5
        umulh   x11, x5, x5
        mul     x12, x2, x16
        umulh   x13, x2, x16
        usra    v9.2d, v10.2d, #29
        and     v10.16b, v13.16b, v0.16b
        usra    v10.2d, v12.2d, #29
        and     v12.16b, v20.16b, v0.16b
        adds    x9, x9, x12
        usra    v12.2d, v13.2d, #29
        and     v13.16b, v21.16b, v0.16b
        usra    v13.2d, v20.2d, #29
        and     v15.16b, v22.16b, v0.16b
        adc     x11, x11, x13
        mul     x12, x3, x15
        umulh   x13, x3, x15
        adds    x9, x9, x12
        usra    v15.2d, v21.2d, #29
        and     v16.16b, v23.16b, v0.16b
        usra    v16.2d, v22.2d, #29
        and     v17.16b, v24.16b, v0.16b
        adc     x11, x11, x13
        mul     x12, x4, x14
        umulh   x13, x4, x14
        adds    x9, x9, x12
        usra    v17.2d, v23.2d, #29
        and     v18.16b, v25.16b, v0.16b
        usra    v18.2d, v24.2d, #29
        and     v19.16b, v26.16b, v1.16b
        usra    v19.2d, v25.2d, #29
        usra    v11.2d, v26.2d, #28
        adc     x11, x11, x13
        mul     x12, x17, x19
        umulh   x13, x17, x19
        adds    x9, x9, x12
        adc     x11, x11, x13
        adds    x8, x9, x8
        adc     x7, x11, x7
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        and     v20.16b, v11.16b, v0.16b
        and     v21.16b, v14.16b, v0.16b
        usra    v21.2d, v11.2d, #29
        and     v11.16b, v2.16b, v0.16b
        usra    v11.2d, v14.2d, #29
        and     v14.16b, v3.16b, v0.16b
        usra    v14.2d, v2.2d, #29
        and     v2.16b, v4.16b, v0.16b
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        mul     x11, x10, x19
        umulh   x10, x10, x19
        mul     x12, x2, x17
        umulh   x13, x2, x17
        usra    v2.2d, v3.2d, #29
        and     v3.16b, v5.16b, v0.16b
        usra    v3.2d, v4.2d, #29
        and     v4.16b, v6.16b, v0.16b
        adds    x11, x11, x12
        usra    v4.2d, v5.2d, #29
        and     v5.16b, v7.16b, v0.16b
        usra    v5.2d, v6.2d, #29
        and     v6.16b, v8.16b, v0.16b
        adc     x10, x10, x13
        mul     x12, x3, x16
        umulh   x13, x3, x16
        adds    x11, x11, x12
        usra    v6.2d, v7.2d, #29
        and     v7.16b, v9.16b, v0.16b
        usra    v7.2d, v8.2d, #29
        and     v8.16b, v10.16b, v0.16b
        usra    v8.2d, v9.2d, #29
        and     v9.16b, v12.16b, v0.16b
        usra    v9.2d, v10.2d, #29
        and     v10.16b, v13.16b, v0.16b
        adc     x10, x10, x13
        mul     x12, x4, x15
        umulh   x13, x4, x15
        adds    x11, x11, x12
        usra    v10.2d, v12.2d, #29
        and     v12.16b, v15.16b, v0.16b
        usra    v12.2d, v13.2d, #29
        and     v13.16b, v16.16b, v0.16b
        usra    v13.2d, v15.2d, #29
        and     v15.16b, v17.16b, v0.16b
        usra    v15.2d, v16.2d, #29
        and     v0.16b, v18.16b, v0.16b
        adc     x10, x10, x13
        mul     x12, x5, x14
        umulh   x13, x5, x14
        adds    x11, x11, x12
        usra    v0.2d, v17.2d, #29
        and     v1.16b, v19.16b, v1.16b
        usra    v1.2d, v18.2d, #29
        usra    v20.2d, v19.2d, #28
        shl     v16.2d, v21.2d, #29
        adc     x10, x10, x13
        adds    x8, x11, x8
        adc     x7, x10, x7
        and     x10, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        add     x11, sp, #768
        stp     x9, x10, [x11, #48]
        mul     x9, x6, x6
        umulh   x6, x6, x6
        mul     x10, x2, x19
        umulh   x2, x2, x19
        adds    x9, x9, x10
        add     v16.2d, v20.2d, v16.2d
        shl     v17.2d, v14.2d, #29
        add     v17.2d, v11.2d, v17.2d
        shl     v18.2d, v3.2d, #29
        add     v18.2d, v2.2d, v18.2d
        shl     v19.2d, v5.2d, #29
        adc     x2, x6, x2
        mul     x6, x3, x17
        umulh   x3, x3, x17
        adds    x6, x9, x6
        add     v19.2d, v4.2d, v19.2d
        shl     v22.2d, v7.2d, #29
        add     v22.2d, v6.2d, v22.2d
        shl     v23.2d, v9.2d, #29
        adc     x2, x2, x3
        mul     x3, x4, x16
        umulh   x4, x4, x16
        add     v23.2d, v8.2d, v23.2d
        shl     v24.2d, v12.2d, #29
        adds    x3, x6, x3
        add     v24.2d, v10.2d, v24.2d
        shl     v25.2d, v15.2d, #29
        add     v25.2d, v13.2d, v25.2d
        shl     v26.2d, v1.2d, #29
        adc     x2, x2, x4
        mul     x4, x5, x15
        umulh   x5, x5, x15
        adds    x3, x3, x4
        add     v26.2d, v0.2d, v26.2d
        trn1    v27.2d, v16.2d, v17.2d
        trn2    v16.2d, v16.2d, v17.2d
        trn1    v17.2d, v18.2d, v19.2d
        trn2    v18.2d, v18.2d, v19.2d
        adc     x2, x2, x5
        adds    x3, x3, x8
        stp     q27, q17, [sp, #528]
        stp     q16, q18, [sp, #288]
        trn1    v16.2d, v22.2d, v23.2d
        trn2    v17.2d, v22.2d, v23.2d
        trn1    v18.2d, v24.2d, v25.2d
        trn2    v19.2d, v24.2d, v25.2d
        adc     x2, x2, x7
        and     x4, x3, #0x1ffffffffffffff
        lsr     x3, x3, #57
        orr     x3, x3, x2, lsl #7
        lsr     x2, x2, #57
        stp     q16, q18, [sp, #560]
        stp     q17, q19, [sp, #320]
        str     d26, [sp, #592]
        ext     v16.16b, v26.16b, v26.16b, #8
        adds    x3, x22, x3
        str     d16, [sp, #352]
        adc     x2, xzr, x2
        and     x5, x3, #0x3ffffffffffffff
        lsr     x3, x3, #58
        orr     x2, x3, x2, lsl #6
        add     x2, x20, x2
        add     x3, sp, #768
        stp     x5, x2, [x3]
        str     x4, [x3, #64]
        uzp1    v16.4s, v20.4s, v21.4s
        uzp1    v11.4s, v11.4s, v14.4s
        uzp1    v2.4s, v2.4s, v3.4s
        uzp1    v3.4s, v4.4s, v5.4s
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        uzp1    v4.4s, v6.4s, v7.4s
        uzp1    v5.4s, v8.4s, v9.4s
        uzp1    v6.4s, v10.4s, v12.4s
        uzp1    v7.4s, v13.4s, v15.4s
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        uzp1    v0.4s, v0.4s, v1.4s
        movi    v1.2d, #0xffffffff
        ldr     x1, [x1, #64]
        ldp     x10, x11, [sp, #288]
        ldp     x12, x13, [sp, #304]
        ldp     x14, x15, [sp, #320]
        ldp     x16, x17, [sp, #336]
        ldr     x19, [sp, #352]
        ushr    v1.2d, v1.2d, #3
        movi    v8.2d, #0xffffffff
        ushr    v8.2d, v8.2d, #4
        ext     v9.16b, v0.16b, v16.16b, #8
        ext     v10.16b, v16.16b, v11.16b, #8
        ext     v12.16b, v11.16b, v2.16b, #8
        ext     v13.16b, v2.16b, v3.16b, #8
        ext     v14.16b, v3.16b, v4.16b, #8
        ext     v15.16b, v4.16b, v5.16b, #8
        ext     v17.16b, v5.16b, v6.16b, #8
        ext     v18.16b, v6.16b, v7.16b, #8
        ext     v19.16b, v7.16b, v0.16b, #8
        umull   v20.2d, v16.2s, v16.2s
        add     x2, x2, x10
        add     x3, x3, x11
        add     x4, x4, x12
        add     x5, x5, x13
        umull2  v21.2d, v16.4s, v16.4s
        shl     v22.4s, v16.4s, #1
        add     x6, x6, x14
        add     x7, x7, x15
        add     x8, x8, x16
        add     x9, x9, x17
        add     x1, x1, x19
        lsl     x10, x3, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x9, #1
        umull   v23.2d, v22.2s, v10.2s
        lsl     x17, x1, #1
        mul     x19, x2, x2
        umulh   x20, x2, x2
        mul     x21, x10, x17
        umulh   x22, x10, x17
        umlal   v21.2d, v22.2s, v11.2s
        umull   v24.2d, v22.2s, v12.2s
        umull   v25.2d, v22.2s, v2.2s
        umull   v26.2d, v22.2s, v13.2s
        umull   v27.2d, v22.2s, v3.2s
        umull   v28.2d, v22.2s, v14.2s
        umull   v29.2d, v22.2s, v4.2s
        adds    x19, x19, x21
        umlal2  v24.2d, v22.4s, v10.4s
        adc     x20, x20, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x19, x19, x21
        umlal2  v25.2d, v22.4s, v11.4s
        umlal2  v26.2d, v22.4s, v12.4s
        adc     x20, x20, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x19, x19, x21
        umlal2  v27.2d, v22.4s, v2.4s
        adc     x20, x20, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x19, x19, x21
        umlal2  v28.2d, v22.4s, v13.4s
        umlal2  v29.2d, v22.4s, v3.4s
        shl     v10.4s, v16.4s, #2
        umlal2  v20.2d, v10.4s, v0.4s
        adc     x20, x20, x22
        and     x21, x19, #0x3ffffffffffffff
        lsr     x19, x19, #58
        umlal   v25.2d, v11.2s, v11.2s
        umlal2  v27.2d, v11.4s, v11.4s
        shl     v10.4s, v11.4s, #1
        orr     x19, x19, x20, lsl #6
        lsr     x20, x20, #58
        mul     x22, x7, x14
        umulh   x7, x7, x14
        mul     x23, x2, x10
        umulh   x10, x2, x10
        umlal   v26.2d, v10.2s, v12.2s
        umlal   v27.2d, v10.2s, v2.2s
        adds    x22, x22, x23
        umlal   v28.2d, v10.2s, v13.2s
        umlal   v29.2d, v10.2s, v3.2s
        adc     x7, x7, x10
        mul     x10, x11, x17
        umulh   x23, x11, x17
        adds    x10, x22, x10
        umlal2  v28.2d, v10.4s, v12.4s
        umlal2  v29.2d, v10.4s, v2.4s
        shl     v10.4s, v11.4s, #2
        adc     x7, x7, x23
        mul     x22, x12, x16
        umulh   x23, x12, x16
        adds    x10, x10, x22
        umlal   v20.2d, v10.2s, v0.2s
        umlal   v23.2d, v10.2s, v9.2s
        adc     x7, x7, x23
        mul     x22, x13, x15
        umulh   x23, x13, x15
        adds    x10, x10, x22
        umlal2  v20.2d, v10.4s, v7.4s
        umlal2  v23.2d, v10.4s, v19.4s
        adc     x7, x7, x23
        adds    x10, x10, x19
        umlal2  v21.2d, v10.4s, v0.4s
        umlal   v29.2d, v2.2s, v2.2s
        shl     v10.4s, v2.4s, #2
        adc     x7, x7, x20
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        umlal   v20.2d, v10.2s, v7.2s
        umlal   v23.2d, v10.2s, v19.2s
        orr     x10, x10, x7, lsl #6
        lsr     x7, x7, #58
        mul     x20, x3, x3
        umulh   x22, x3, x3
        mul     x23, x2, x11
        umulh   x24, x2, x11
        umlal   v21.2d, v10.2s, v0.2s
        umlal   v24.2d, v10.2s, v9.2s
        adds    x20, x20, x23
        umlal2  v20.2d, v10.4s, v6.4s
        umlal2  v23.2d, v10.4s, v18.4s
        adc     x22, x22, x24
        mul     x23, x12, x17
        umulh   x24, x12, x17
        adds    x20, x20, x23
        umlal2  v21.2d, v10.4s, v7.4s
        umlal2  v24.2d, v10.4s, v19.4s
        adc     x22, x22, x24
        mul     x23, x13, x16
        umulh   x24, x13, x16
        adds    x20, x20, x23
        umlal2  v25.2d, v10.4s, v0.4s
        shl     v10.4s, v3.4s, #2
        umlal   v20.2d, v10.2s, v6.2s
        adc     x22, x22, x24
        mul     x23, x14, x15
        umulh   x24, x14, x15
        adds    x20, x20, x23
        umlal   v23.2d, v10.2s, v18.2s
        umlal   v21.2d, v10.2s, v7.2s
        adc     x22, x22, x24
        adds    x10, x20, x10
        umlal   v24.2d, v10.2s, v19.2s
        umlal   v25.2d, v10.2s, v0.2s
        adc     x7, x22, x7
        and     x20, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        umlal   v26.2d, v10.2s, v9.2s
        umlal2  v20.2d, v10.4s, v5.4s
        orr     x10, x10, x7, lsl #6
        lsr     x7, x7, #58
        mul     x22, x8, x15
        umulh   x8, x8, x15
        mul     x23, x2, x12
        umulh   x24, x2, x12
        adds    x22, x22, x23
        umlal2  v23.2d, v10.4s, v17.4s
        umlal2  v21.2d, v10.4s, v6.4s
        adc     x8, x8, x24
        mul     x23, x3, x11
        umulh   x11, x3, x11
        adds    x22, x22, x23
        umlal2  v24.2d, v10.4s, v18.4s
        umlal2  v25.2d, v10.4s, v7.4s
        adc     x8, x8, x11
        mul     x11, x13, x17
        umulh   x23, x13, x17
        adds    x11, x22, x11
        umlal2  v26.2d, v10.4s, v19.4s
        umlal2  v27.2d, v10.4s, v0.4s
        shl     v10.4s, v4.4s, #1
        adc     x8, x8, x23
        mul     x22, x14, x16
        umulh   x23, x14, x16
        adds    x11, x11, x22
        umlal2  v20.2d, v10.4s, v4.4s
        shl     v10.4s, v4.4s, #2
        adc     x8, x8, x23
        adds    x10, x11, x10
        umlal   v20.2d, v10.2s, v5.2s
        umlal   v23.2d, v10.2s, v17.2s
        umlal   v21.2d, v10.2s, v6.2s
        adc     x7, x8, x7
        and     x8, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        umlal   v24.2d, v10.2s, v18.2s
        umlal   v25.2d, v10.2s, v7.2s
        orr     x10, x10, x7, lsl #6
        lsr     x7, x7, #58
        stp     x20, x8, [sp, #232]
        mul     x8, x4, x4
        umulh   x11, x4, x4
        mul     x20, x2, x13
        umulh   x22, x2, x13
        umlal   v26.2d, v10.2s, v19.2s
        umlal   v27.2d, v10.2s, v0.2s
        adds    x8, x8, x20
        umlal   v28.2d, v10.2s, v9.2s
        umlal2  v23.2d, v10.4s, v15.4s
        adc     x11, x11, x22
        mul     x20, x3, x12
        umulh   x22, x3, x12
        adds    x8, x8, x20
        umlal2  v21.2d, v10.4s, v5.4s
        umlal2  v24.2d, v10.4s, v17.4s
        adc     x11, x11, x22
        mul     x20, x14, x17
        umulh   x22, x14, x17
        adds    x8, x8, x20
        umlal2  v25.2d, v10.4s, v6.4s
        umlal2  v26.2d, v10.4s, v18.4s
        adc     x11, x11, x22
        mul     x20, x15, x16
        umulh   x22, x15, x16
        adds    x8, x8, x20
        umlal2  v27.2d, v10.4s, v7.4s
        umlal2  v28.2d, v10.4s, v19.4s
        adc     x11, x11, x22
        adds    x8, x8, x10
        umlal2  v29.2d, v10.4s, v0.4s
        shl     v10.4s, v5.4s, #1
        umlal   v21.2d, v10.2s, v5.2s
        adc     x7, x11, x7
        and     x10, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        umlal2  v25.2d, v10.4s, v5.4s
        shl     v10.4s, v5.4s, #2
        umlal   v24.2d, v10.2s, v17.2s
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        mul     x11, x9, x16
        umulh   x9, x9, x16
        mul     x20, x2, x14
        umulh   x22, x2, x14
        adds    x11, x11, x20
        umlal   v25.2d, v10.2s, v6.2s
        umlal   v26.2d, v10.2s, v18.2s
        umlal   v27.2d, v10.2s, v7.2s
        umlal   v28.2d, v10.2s, v19.2s
        adc     x9, x9, x22
        mul     x20, x3, x13
        umulh   x22, x3, x13
        adds    x11, x11, x20
        umlal   v29.2d, v10.2s, v0.2s
        umlal2  v26.2d, v10.4s, v17.4s
        adc     x9, x9, x22
        mul     x20, x4, x12
        umulh   x12, x4, x12
        adds    x11, x11, x20
        umlal2  v27.2d, v10.4s, v6.4s
        umlal2  v28.2d, v10.4s, v18.4s
        adc     x9, x9, x12
        mul     x12, x15, x17
        umulh   x20, x15, x17
        adds    x11, x11, x12
        umlal2  v29.2d, v10.4s, v7.4s
        shl     v10.4s, v6.4s, #1
        umlal   v27.2d, v10.2s, v6.2s
        adc     x9, x9, x20
        adds    x8, x11, x8
        umlal2  v29.2d, v10.4s, v6.4s
        shl     v10.4s, v6.4s, #2
        umlal   v28.2d, v10.2s, v18.2s
        adc     x7, x9, x7
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        umlal   v29.2d, v10.2s, v7.2s
        stp     q20, q23, [sp, #848]
        stp     q21, q24, [sp, #880]
        stp     q25, q26, [sp, #912]
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        stp     x10, x9, [sp, #248]
        mul     x9, x5, x5
        umulh   x10, x5, x5
        mul     x11, x2, x15
        umulh   x12, x2, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x3, x14
        umulh   x12, x3, x14
        adds    x9, x9, x11
        stp     q27, q28, [sp, #944]
        adc     x10, x10, x12
        mul     x11, x4, x13
        umulh   x12, x4, x13
        adds    x9, x9, x11
        str     q29, [sp, #976]
        shl     v10.4s, v16.4s, #1
        umull   v12.2d, v10.2s, v15.2s
        umull   v16.2d, v10.2s, v5.2s
        umull   v20.2d, v10.2s, v17.2s
        umull   v21.2d, v10.2s, v6.2s
        umull   v22.2d, v10.2s, v18.2s
        umull   v23.2d, v10.2s, v7.2s
        adc     x10, x10, x12
        mul     x11, x16, x17
        umulh   x12, x16, x17
        adds    x9, x9, x11
        umull   v24.2d, v10.2s, v19.2s
        umull   v25.2d, v10.2s, v0.2s
        adc     x10, x10, x12
        adds    x8, x9, x8
        umull   v26.2d, v10.2s, v9.2s
        umlal2  v12.2d, v10.4s, v14.4s
        adc     x7, x10, x7
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        umlal2  v16.2d, v10.4s, v4.4s
        umlal2  v20.2d, v10.4s, v15.4s
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        mul     x10, x1, x17
        umulh   x1, x1, x17
        mul     x11, x2, x16
        umulh   x12, x2, x16
        adds    x10, x10, x11
        umlal2  v21.2d, v10.4s, v5.4s
        umlal2  v22.2d, v10.4s, v17.4s
        adc     x1, x1, x12
        mul     x11, x3, x15
        umulh   x12, x3, x15
        adds    x10, x10, x11
        umlal2  v23.2d, v10.4s, v6.4s
        umlal2  v24.2d, v10.4s, v18.4s
        adc     x1, x1, x12
        mul     x11, x4, x14
        umulh   x12, x4, x14
        adds    x10, x10, x11
        umlal2  v25.2d, v10.4s, v7.4s
        umlal2  v26.2d, v10.4s, v19.4s
        shl     v10.4s, v11.4s, #1
        adc     x1, x1, x12
        mul     x11, x5, x13
        umulh   x12, x5, x13
        adds    x10, x10, x11
        umlal   v12.2d, v10.2s, v14.2s
        umlal   v16.2d, v10.2s, v4.2s
        adc     x1, x1, x12
        adds    x8, x10, x8
        umlal   v20.2d, v10.2s, v15.2s
        umlal   v21.2d, v10.2s, v5.2s
        adc     x1, x1, x7
        and     x7, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        umlal   v22.2d, v10.2s, v17.2s
        umlal   v23.2d, v10.2s, v6.2s
        orr     x8, x8, x1, lsl #6
        lsr     x1, x1, #58
        stp     x9, x7, [sp, #264]
        mul     x7, x6, x6
        umulh   x6, x6, x6
        mul     x9, x2, x17
        umulh   x2, x2, x17
        adds    x7, x7, x9
        umlal   v24.2d, v10.2s, v18.2s
        umlal   v25.2d, v10.2s, v7.2s
        umlal   v26.2d, v10.2s, v19.2s
        umlal2  v12.2d, v10.4s, v13.4s
        adc     x2, x6, x2
        mul     x6, x3, x16
        umulh   x3, x3, x16
        adds    x6, x7, x6
        umlal2  v16.2d, v10.4s, v3.4s
        umlal2  v20.2d, v10.4s, v14.4s
        adc     x2, x2, x3
        mul     x3, x4, x15
        umulh   x4, x4, x15
        adds    x3, x6, x3
        umlal2  v21.2d, v10.4s, v4.4s
        umlal2  v22.2d, v10.4s, v15.4s
        adc     x2, x2, x4
        mul     x4, x5, x14
        umulh   x5, x5, x14
        adds    x3, x3, x4
        umlal2  v23.2d, v10.4s, v5.4s
        umlal2  v24.2d, v10.4s, v17.4s
        adc     x2, x2, x5
        adds    x3, x3, x8
        umlal2  v25.2d, v10.4s, v6.4s
        umlal2  v26.2d, v10.4s, v18.4s
        adc     x1, x2, x1
        and     x2, x3, #0x1ffffffffffffff
        lsr     x3, x3, #57
        umlal2  v16.2d, v2.4s, v2.4s
        shl     v2.4s, v2.4s, #1
        umlal   v12.2d, v2.2s, v13.2s
        orr     x3, x3, x1, lsl #7
        lsr     x1, x1, #57
        umlal   v16.2d, v2.2s, v3.2s
        umlal   v20.2d, v2.2s, v14.2s
        adds    x3, x21, x3
        umlal   v21.2d, v2.2s, v4.2s
        umlal   v22.2d, v2.2s, v15.2s
        adc     x1, xzr, x1
        and     x4, x3, #0x3ffffffffffffff
        lsr     x3, x3, #58
        umlal   v23.2d, v2.2s, v5.2s
        umlal   v24.2d, v2.2s, v17.2s
        orr     x1, x3, x1, lsl #6
        umlal   v25.2d, v2.2s, v6.2s
        umlal   v26.2d, v2.2s, v18.2s
        add     x1, x19, x1
        umlal2  v20.2d, v2.4s, v13.4s
        umlal2  v21.2d, v2.4s, v3.4s
        stp     x4, x1, [sp, #216]
        str     x2, [sp, #280]
        mov     x1, #0xffffffffffffffc
        mov     x2, #0x7fffffffffffffc
        add     x3, sp, #768
        ldp     x4, x5, [x3]
        ldp     x6, x7, [x3, #16]
        ldp     x8, x9, [x3, #32]
        ldp     x10, x11, [x3, #48]
        ldr     x3, [x3, #64]
        ldp     x12, x13, [sp, #288]
        ldp     x14, x15, [sp, #304]
        ldp     x16, x17, [sp, #320]
        ldp     x19, x20, [sp, #336]
        ldr     x21, [sp, #352]
        ldr     x22, [sp, #528]
        ldr     x23, [sp, #536]
        ldr     x24, [sp, #544]
        ldr     x25, [sp, #552]
        umlal2  v22.2d, v2.4s, v14.4s
        umlal2  v23.2d, v2.4s, v4.4s
        ldr     x26, [sp, #560]
        ldr     x27, [sp, #568]
        ldr     x28, [sp, #576]
        umlal2  v24.2d, v2.4s, v15.4s
        umlal2  v25.2d, v2.4s, v5.4s
        ldr     x29, [sp, #584]
        ldr     x30, [sp, #592]
        add     x4, x4, x1
        sub     x4, x4, x12
        umlal2  v26.2d, v2.4s, v17.4s
        umlal   v21.2d, v3.2s, v3.2s
        sub     x4, x4, x22
        add     x5, x5, x1
        sub     x5, x5, x13
        sub     x5, x5, x23
        add     x6, x6, x1
        sub     x6, x6, x14
        umlal2  v23.2d, v3.4s, v3.4s
        shl     v2.4s, v3.4s, #1
        umlal   v22.2d, v2.2s, v14.2s
        sub     x6, x6, x24
        add     x7, x7, x1
        sub     x7, x7, x15
        sub     x7, x7, x25
        add     x8, x8, x1
        sub     x8, x8, x16
        umlal   v23.2d, v2.2s, v4.2s
        umlal   v24.2d, v2.2s, v15.2s
        sub     x8, x8, x26
        add     x9, x9, x1
        sub     x9, x9, x17
        sub     x9, x9, x27
        add     x10, x10, x1
        sub     x10, x10, x19
        sub     x10, x10, x28
        add     x1, x11, x1
        sub     x1, x1, x20
        umlal   v25.2d, v2.2s, v5.2s
        umlal   v26.2d, v2.2s, v17.2s
        sub     x1, x1, x29
        add     x2, x3, x2
        sub     x2, x2, x21
        umlal2  v24.2d, v2.4s, v14.4s
        umlal2  v25.2d, v2.4s, v4.4s
        sub     x2, x2, x30
        and     x3, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x4, x5, x4
        umlal2  v26.2d, v2.4s, v15.4s
        umlal   v25.2d, v4.2s, v4.2s
        shl     v2.4s, v4.4s, #1
        and     x5, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        umlal   v26.2d, v2.2s, v15.2s
        shl     v2.4s, v5.4s, #2
        umlal   v12.2d, v2.2s, v9.2s
        add     x4, x6, x4
        umlal2  v12.2d, v2.4s, v19.4s
        umlal2  v16.2d, v2.4s, v0.4s
        shl     v2.4s, v6.4s, #2
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        umlal   v12.2d, v2.2s, v19.2s
        umlal   v16.2d, v2.2s, v0.2s
        add     x4, x7, x4
        umlal   v20.2d, v2.2s, v9.2s
        umlal2  v12.2d, v2.4s, v18.4s
        and     x7, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        umlal2  v16.2d, v2.4s, v7.4s
        umlal2  v20.2d, v2.4s, v19.4s
        stp     x6, x7, [x0, #160]
        add     x4, x8, x4
        umlal2  v21.2d, v2.4s, v0.4s
        shl     v2.4s, v7.4s, #1
        umlal   v16.2d, v2.2s, v7.2s
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        umlal2  v21.2d, v2.4s, v7.4s
        shl     v2.4s, v7.4s, #2
        umlal   v20.2d, v2.2s, v19.2s
        add     x4, x9, x4
        umlal   v21.2d, v2.2s, v0.2s
        umlal   v22.2d, v2.2s, v9.2s
        and     x7, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        umlal2  v22.2d, v2.4s, v19.4s
        umlal2  v23.2d, v2.4s, v0.4s
        shl     v2.4s, v0.4s, #1
        stp     x6, x7, [x0, #176]
        add     x4, x10, x4
        umlal   v23.2d, v2.2s, v0.2s
        umlal2  v25.2d, v2.4s, v0.4s
        shl     v0.4s, v0.4s, #2
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        umlal   v24.2d, v0.2s, v9.2s
        ldp     q0, q2, [sp, #848]
        ldp     q3, q4, [sp, #880]
        ldp     q5, q6, [sp, #912]
        ldp     q7, q9, [sp, #944]
        ldr     q10, [sp, #976]
        add     x1, x1, x4
        and     v11.16b, v0.16b, v1.16b
        and     v13.16b, v2.16b, v1.16b
        and     x4, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        stp     x6, x4, [x0, #192]
        add     x1, x2, x1
        usra    v13.2d, v0.2d, #29
        and     v0.16b, v3.16b, v1.16b
        usra    v0.2d, v2.2d, #29
        and     v2.16b, v4.16b, v1.16b
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        usra    v2.2d, v3.2d, #29
        and     v3.16b, v5.16b, v1.16b
        usra    v3.2d, v4.2d, #29
        and     v4.16b, v6.16b, v1.16b
        add     x1, x3, x1
        usra    v4.2d, v5.2d, #29
        and     v5.16b, v7.16b, v1.16b
        usra    v5.2d, v6.2d, #29
        and     v6.16b, v9.16b, v1.16b
        and     x3, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        usra    v6.2d, v7.2d, #29
        and     v7.16b, v10.16b, v1.16b
        usra    v7.2d, v9.2d, #29
        and     v9.16b, v12.16b, v1.16b
        add     x1, x5, x1
        usra    v9.2d, v10.2d, #29
        and     v10.16b, v16.16b, v1.16b
        usra    v10.2d, v12.2d, #29
        and     v12.16b, v20.16b, v1.16b
        stp     x3, x1, [x0, #144]
        str     x2, [x0, #208]
        usra    v12.2d, v16.2d, #29
        and     v14.16b, v21.16b, v1.16b
        usra    v14.2d, v20.2d, #29
        and     v15.16b, v22.16b, v1.16b
        usra    v15.2d, v21.2d, #29
        and     v16.16b, v23.16b, v1.16b
        usra    v16.2d, v22.2d, #29
        and     v17.16b, v24.16b, v1.16b
        usra    v17.2d, v23.2d, #29
        and     v18.16b, v25.16b, v1.16b
        usra    v18.2d, v24.2d, #29
        and     v19.16b, v26.16b, v8.16b
        usra    v19.2d, v25.2d, #29
        usra    v11.2d, v26.2d, #28
        and     v20.16b, v11.16b, v1.16b
        and     v21.16b, v13.16b, v1.16b
        usra    v21.2d, v11.2d, #29
        and     v11.16b, v0.16b, v1.16b
        usra    v11.2d, v13.2d, #29
        and     v13.16b, v2.16b, v1.16b
        usra    v13.2d, v0.2d, #29
        and     v0.16b, v3.16b, v1.16b
        usra    v0.2d, v2.2d, #29
        and     v2.16b, v4.16b, v1.16b
        usra    v2.2d, v3.2d, #29
        and     v3.16b, v5.16b, v1.16b
        usra    v3.2d, v4.2d, #29
        and     v4.16b, v6.16b, v1.16b
        usra    v4.2d, v5.2d, #29
        and     v5.16b, v7.16b, v1.16b
        usra    v5.2d, v6.2d, #29
        and     v6.16b, v9.16b, v1.16b
        usra    v6.2d, v7.2d, #29
        and     v7.16b, v10.16b, v1.16b
        usra    v7.2d, v9.2d, #29
        and     v9.16b, v12.16b, v1.16b
        usra    v9.2d, v10.2d, #29
        and     v10.16b, v14.16b, v1.16b
        usra    v10.2d, v12.2d, #29
        and     v12.16b, v15.16b, v1.16b
        usra    v12.2d, v14.2d, #29
        and     v14.16b, v16.16b, v1.16b
        usra    v14.2d, v15.2d, #29
        and     v15.16b, v17.16b, v1.16b
        usra    v15.2d, v16.2d, #29
        and     v1.16b, v18.16b, v1.16b
        usra    v1.2d, v17.2d, #29
        and     v8.16b, v19.16b, v8.16b
        usra    v8.2d, v18.2d, #29
        usra    v20.2d, v19.2d, #28
        shl     v16.2d, v21.2d, #29
        add     v16.2d, v20.2d, v16.2d
        shl     v13.2d, v13.2d, #29
        add     v11.2d, v11.2d, v13.2d
        shl     v2.2d, v2.2d, #29
        add     v0.2d, v0.2d, v2.2d
        shl     v2.2d, v4.2d, #29
        add     v2.2d, v3.2d, v2.2d
        shl     v3.2d, v6.2d, #29
        add     v3.2d, v5.2d, v3.2d
        shl     v4.2d, v9.2d, #29
        add     v4.2d, v7.2d, v4.2d
        shl     v5.2d, v12.2d, #29
        add     v5.2d, v10.2d, v5.2d
        shl     v6.2d, v15.2d, #29
        add     v6.2d, v14.2d, v6.2d
        shl     v7.2d, v8.2d, #29
        add     v1.2d, v1.2d, v7.2d
        trn1    v7.2d, v16.2d, v11.2d
        trn2    v8.2d, v16.2d, v11.2d
        trn1    v9.2d, v0.2d, v2.2d
        trn2    v0.2d, v0.2d, v2.2d
        stp     q7, q9, [sp, #368]
        stp     q8, q0, [sp, #608]
        trn1    v0.2d, v3.2d, v4.2d
        trn2    v2.2d, v3.2d, v4.2d
        trn1    v3.2d, v5.2d, v6.2d
        trn2    v4.2d, v5.2d, v6.2d
        stp     q0, q3, [sp, #400]
        stp     q2, q4, [sp, #640]
        str     d1, [sp, #432]
        ext     v0.16b, v1.16b, v1.16b, #8
        str     d0, [sp, #672]
        ldp     x1, x2, [sp, #144]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [sp, #192]
        ldr     x9, [sp, #208]
        ldp     x10, x11, [sp, #368]
        ldp     x12, x13, [sp, #384]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [sp, #416]
        ldr     x19, [sp, #432]
        mov     x20, #0x7fffffffffffffe
        mov     x21, #0x3fffffffffffffe
        add     x1, x1, x20
        sub     x1, x1, x10
        add     x1, x1, x1, lsl #1
        add     x2, x2, x20
        sub     x2, x2, x11
        add     x2, x2, x2, lsl #1
        add     x3, x3, x20
        sub     x3, x3, x12
        add     x3, x3, x3, lsl #1
        add     x4, x4, x20
        sub     x4, x4, x13
        add     x4, x4, x4, lsl #1
        add     x5, x5, x20
        sub     x5, x5, x14
        add     x5, x5, x5, lsl #1
        add     x6, x6, x20
        sub     x6, x6, x15
        add     x6, x6, x6, lsl #1
        add     x7, x7, x20
        sub     x7, x7, x16
        add     x7, x7, x7, lsl #1
        add     x8, x8, x20
        sub     x8, x8, x17
        add     x8, x8, x8, lsl #1
        add     x9, x9, x21
        sub     x9, x9, x19
        add     x9, x9, x9, lsl #1
        stp     x1, x2, [sp, #448]
        stp     x3, x4, [sp, #464]
        stp     x5, x6, [sp, #480]
        stp     x7, x8, [sp, #496]
        str     x9, [sp, #512]
        lsl     x10, x2, #1
        lsl     x11, x3, #1
        lsl     x12, x4, #1
        lsl     x13, x5, #1
        lsl     x14, x6, #1
        lsl     x15, x7, #1
        lsl     x16, x8, #1
        lsl     x17, x9, #1
        mul     x19, x1, x1
        umulh   x20, x1, x1
        mul     x21, x10, x17
        umulh   x22, x10, x17
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x19, x19, x21
        adc     x20, x20, x22
        ldr     x21, [sp, #216]
        mov     x22, #0xffffffffffffffc
        add     x21, x21, x22
        ldr     x22, [sp, #144]
        sub     x21, x21, x22
        ldr     x22, [sp, #608]
        sub     x21, x21, x22
        add     x22, sp, #688
        str     x21, [x22]
        mov     x22, #0x7fffffffffffffe0
        sub     x21, x22, x21, lsl #2
        adds    x19, x19, x21
        adc     x20, x20, xzr
        and     x21, x19, #0x3ffffffffffffff
        lsr     x19, x19, #58
        orr     x19, x19, x20, lsl #6
        lsr     x20, x20, #58
        mul     x22, x6, x14
        umulh   x6, x6, x14
        mul     x23, x1, x10
        umulh   x10, x1, x10
        adds    x22, x22, x23
        adc     x6, x6, x10
        mul     x10, x11, x17
        umulh   x23, x11, x17
        adds    x10, x22, x10
        adc     x6, x6, x23
        mul     x22, x12, x16
        umulh   x23, x12, x16
        adds    x10, x10, x22
        adc     x6, x6, x23
        mul     x22, x13, x15
        umulh   x23, x13, x15
        adds    x10, x10, x22
        adc     x6, x6, x23
        ldr     x22, [sp, #224]
        mov     x23, #0xffffffffffffffc
        add     x22, x22, x23
        ldr     x23, [sp, #152]
        sub     x22, x22, x23
        ldr     x23, [sp, #616]
        sub     x22, x22, x23
        add     x23, sp, #688
        str     x22, [x23, #8]
        mov     x23, #0x7fffffffffffffe0
        sub     x22, x23, x22, lsl #2
        adds    x10, x10, x19
        adc     x6, x6, x20
        adds    x10, x10, x22
        adc     x6, x6, xzr
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x10, x10, x6, lsl #6
        lsr     x6, x6, #58
        mul     x20, x2, x2
        umulh   x22, x2, x2
        mul     x23, x1, x11
        umulh   x24, x1, x11
        adds    x20, x20, x23
        adc     x22, x22, x24
        mul     x23, x12, x17
        umulh   x24, x12, x17
        adds    x20, x20, x23
        adc     x22, x22, x24
        mul     x23, x13, x16
        umulh   x24, x13, x16
        adds    x20, x20, x23
        adc     x22, x22, x24
        mul     x23, x14, x15
        umulh   x24, x14, x15
        adds    x20, x20, x23
        adc     x22, x22, x24
        ldr     x23, [sp, #232]
        mov     x24, #0xffffffffffffffc
        add     x23, x23, x24
        ldr     x24, [sp, #160]
        sub     x23, x23, x24
        ldr     x24, [sp, #624]
        sub     x23, x23, x24
        add     x24, sp, #688
        str     x23, [x24, #16]
        mov     x24, #0x7fffffffffffffe0
        sub     x23, x24, x23, lsl #2
        adds    x10, x20, x10
        adc     x6, x22, x6
        adds    x10, x10, x23
        adc     x6, x6, xzr
        and     x20, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x10, x10, x6, lsl #6
        lsr     x6, x6, #58
        mul     x22, x7, x15
        umulh   x7, x7, x15
        mul     x23, x1, x12
        umulh   x24, x1, x12
        adds    x22, x22, x23
        adc     x7, x7, x24
        mul     x23, x2, x11
        umulh   x11, x2, x11
        adds    x22, x22, x23
        adc     x7, x7, x11
        mul     x11, x13, x17
        umulh   x23, x13, x17
        adds    x11, x22, x11
        adc     x7, x7, x23
        mul     x22, x14, x16
        umulh   x23, x14, x16
        adds    x11, x11, x22
        adc     x7, x7, x23
        ldr     x22, [sp, #240]
        mov     x23, #0xffffffffffffffc
        add     x22, x22, x23
        ldr     x23, [sp, #168]
        sub     x22, x22, x23
        ldr     x23, [sp, #632]
        sub     x22, x22, x23
        add     x23, sp, #688
        str     x22, [x23, #24]
        mov     x23, #0x7fffffffffffffe0
        sub     x22, x23, x22, lsl #2
        adds    x10, x11, x10
        adc     x6, x7, x6
        adds    x7, x10, x22
        adc     x6, x6, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x6, lsl #6
        lsr     x6, x6, #58
        stp     x20, x10, [x0, #16]
        mul     x10, x3, x3
        umulh   x11, x3, x3
        mul     x20, x1, x13
        umulh   x22, x1, x13
        adds    x10, x10, x20
        adc     x11, x11, x22
        mul     x20, x2, x12
        umulh   x22, x2, x12
        adds    x10, x10, x20
        adc     x11, x11, x22
        mul     x20, x14, x17
        umulh   x22, x14, x17
        adds    x10, x10, x20
        adc     x11, x11, x22
        mul     x20, x15, x16
        umulh   x22, x15, x16
        adds    x10, x10, x20
        adc     x11, x11, x22
        ldr     x20, [sp, #248]
        mov     x22, #0xffffffffffffffc
        add     x20, x20, x22
        ldr     x22, [sp, #176]
        sub     x20, x20, x22
        ldr     x22, [sp, #640]
        sub     x20, x20, x22
        add     x22, sp, #688
        str     x20, [x22, #32]
        mov     x22, #0x7fffffffffffffe0
        sub     x20, x22, x20, lsl #2
        adds    x7, x10, x7
        adc     x6, x11, x6
        adds    x7, x7, x20
        adc     x6, x6, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x6, lsl #6
        lsr     x6, x6, #58
        mul     x11, x8, x16
        umulh   x8, x8, x16
        mul     x20, x1, x14
        umulh   x22, x1, x14
        adds    x11, x11, x20
        adc     x8, x8, x22
        mul     x20, x2, x13
        umulh   x22, x2, x13
        adds    x11, x11, x20
        adc     x8, x8, x22
        mul     x20, x3, x12
        umulh   x12, x3, x12
        adds    x11, x11, x20
        adc     x8, x8, x12
        mul     x12, x15, x17
        umulh   x20, x15, x17
        adds    x11, x11, x12
        adc     x8, x8, x20
        ldr     x12, [sp, #256]
        mov     x20, #0xffffffffffffffc
        add     x12, x12, x20
        ldr     x20, [sp, #184]
        sub     x12, x12, x20
        ldr     x20, [sp, #648]
        sub     x12, x12, x20
        add     x20, sp, #688
        str     x12, [x20, #40]
        mov     x20, #0x7fffffffffffffe0
        sub     x12, x20, x12, lsl #2
        adds    x7, x11, x7
        adc     x6, x8, x6
        adds    x7, x7, x12
        adc     x6, x6, xzr
        and     x8, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x6, lsl #6
        lsr     x6, x6, #58
        stp     x10, x8, [x0, #32]
        mul     x8, x4, x4
        umulh   x10, x4, x4
        mul     x11, x1, x15
        umulh   x12, x1, x15
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x2, x14
        umulh   x12, x2, x14
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x3, x13
        umulh   x12, x3, x13
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x16, x17
        umulh   x12, x16, x17
        adds    x8, x8, x11
        adc     x10, x10, x12
        ldr     x11, [sp, #264]
        mov     x12, #0xffffffffffffffc
        add     x11, x11, x12
        ldr     x12, [sp, #192]
        sub     x11, x11, x12
        ldr     x12, [sp, #656]
        sub     x11, x11, x12
        add     x12, sp, #688
        str     x11, [x12, #48]
        mov     x12, #0x7fffffffffffffe0
        sub     x11, x12, x11, lsl #2
        adds    x7, x8, x7
        adc     x6, x10, x6
        adds    x7, x7, x11
        adc     x6, x6, xzr
        and     x8, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x6, lsl #6
        lsr     x6, x6, #58
        mul     x10, x9, x17
        umulh   x9, x9, x17
        mul     x11, x1, x16
        umulh   x12, x1, x16
        adds    x10, x10, x11
        adc     x9, x9, x12
        mul     x11, x2, x15
        umulh   x12, x2, x15
        adds    x10, x10, x11
        adc     x9, x9, x12
        mul     x11, x3, x14
        umulh   x12, x3, x14
        adds    x10, x10, x11
        adc     x9, x9, x12
        mul     x11, x4, x13
        umulh   x12, x4, x13
        adds    x10, x10, x11
        adc     x9, x9, x12
        ldr     x11, [sp, #272]
        mov     x12, #0xffffffffffffffc
        add     x11, x11, x12
        ldr     x12, [sp, #200]
        sub     x11, x11, x12
        ldr     x12, [sp, #664]
        sub     x11, x11, x12
        add     x12, sp, #688
        str     x11, [x12, #56]
        mov     x12, #0x7fffffffffffffe0
        sub     x11, x12, x11, lsl #2
        adds    x7, x10, x7
        adc     x6, x9, x6
        adds    x7, x7, x11
        adc     x6, x6, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x6, lsl #6
        lsr     x6, x6, #58
        stp     x8, x9, [x0, #48]
        mul     x8, x5, x5
        umulh   x5, x5, x5
        mul     x9, x1, x17
        umulh   x1, x1, x17
        adds    x8, x8, x9
        adc     x1, x5, x1
        mul     x5, x2, x16
        umulh   x2, x2, x16
        adds    x5, x8, x5
        adc     x1, x1, x2
        mul     x2, x3, x15
        umulh   x3, x3, x15
        adds    x2, x5, x2
        adc     x1, x1, x3
        mul     x3, x4, x14
        umulh   x4, x4, x14
        adds    x2, x2, x3
        adc     x1, x1, x4
        ldr     x3, [sp, #280]
        mov     x4, #0x7fffffffffffffc
        add     x3, x3, x4
        ldr     x4, [sp, #208]
        sub     x3, x3, x4
        ldr     x4, [sp, #672]
        sub     x3, x3, x4
        add     x4, sp, #688
        str     x3, [x4, #64]
        mov     x4, #0x3fffffffffffffe0
        sub     x3, x4, x3, lsl #2
        adds    x2, x2, x7
        adc     x1, x1, x6
        adds    x2, x2, x3
        adc     x1, x1, xzr
        and     x3, x2, #0x1ffffffffffffff
        lsr     x2, x2, #57
        orr     x2, x2, x1, lsl #7
        lsr     x1, x1, #57
        adds    x2, x21, x2
        adc     x1, xzr, x1
        and     x4, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x1, x2, x1, lsl #6
        add     x1, x19, x1
        stp     x4, x1, [x0]
        str     x3, [x0, #64]
        add     x1, sp, #688
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x1, [x1, #64]
        ldp     x10, x11, [x0]
        ldp     x12, x13, [x0, #16]
        ldp     x14, x15, [x0, #32]
        ldp     x16, x17, [x0, #48]
        ldr     x19, [x0, #64]
        mov     x20, #0x7fffffffffffffe
        mov     x21, #0x3fffffffffffffe
        add     x2, x20, x2, lsl #1
        sub     x2, x2, x10
        add     x3, x20, x3, lsl #1
        sub     x3, x3, x11
        add     x4, x20, x4, lsl #1
        sub     x4, x4, x12
        add     x5, x20, x5, lsl #1
        sub     x5, x5, x13
        add     x6, x20, x6, lsl #1
        sub     x6, x6, x14
        add     x7, x20, x7, lsl #1
        sub     x7, x7, x15
        add     x8, x20, x8, lsl #1
        sub     x8, x8, x16
        add     x9, x20, x9, lsl #1
        sub     x9, x9, x17
        add     x1, x21, x1, lsl #1
        sub     x1, x1, x19
        ldp     x10, x11, [sp, #448]
        ldp     x12, x13, [sp, #464]
        ldp     x14, x15, [sp, #480]
        ldp     x16, x17, [sp, #496]
        ldr     x19, [sp, #512]
        mul     x20, x11, x3
        umulh   x21, x11, x3
        stp     x20, x21, [sp, #0]
        mul     x22, x12, x4
        umulh   x23, x12, x4
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x13, x5
        umulh   x23, x13, x5
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x14, x6
        umulh   x23, x14, x6
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x15, x7
        umulh   x23, x15, x7
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x16, x8
        umulh   x23, x16, x8
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x17, x9
        umulh   x23, x17, x9
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x19, x1
        umulh   x23, x19, x1
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x10, x2
        umulh   x23, x10, x2
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x11, x19
        sub     x23, x1, x3
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x12, x17
        sub     x25, x9, x4
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x13, x16
        sub     x25, x8, x5
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x14, x15
        sub     x25, x7, x6
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        ldr     x24, [sp, #608]
        mov     x25, #0x3ffffffffffffff0
        sub     x24, x25, x24, lsl #3
        adds    x23, x23, x24
        adc     x22, x22, xzr
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        ldp     x25, x26, [sp, #0]
        subs    x20, x20, x25
        sbc     x21, x21, x26
        sub     x25, x12, x19
        sub     x26, x1, x4
        mul     x27, x25, x26
        smulh   x25, x25, x26
        sub     x26, x13, x17
        sub     x28, x9, x5
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        sub     x26, x14, x16
        sub     x28, x8, x6
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        adds    x26, x27, x27
        adc     x25, x25, x25
        sub     x27, x10, x11
        sub     x28, x3, x2
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        adds    x26, x26, x20
        adc     x25, x25, x21
        ldr     x27, [sp, #616]
        mov     x28, #0x3ffffffffffffff0
        sub     x27, x28, x27, lsl #3
        adds    x23, x26, x23
        adc     x22, x25, x22
        adds    x23, x23, x27
        adc     x22, x22, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        stp     x24, x25, [sp, #128]
        ldp     x24, x25, [sp, #16]
        subs    x20, x20, x24
        sbc     x21, x21, x25
        sub     x24, x13, x19
        sub     x25, x1, x5
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x14, x17
        sub     x27, x9, x6
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x25, x15, x16
        sub     x27, x8, x7
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x10, x12
        sub     x27, x4, x2
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x20
        adc     x24, x24, x21
        ldr     x26, [sp, #624]
        mov     x27, #0x3ffffffffffffff0
        sub     x26, x27, x26, lsl #3
        adds    x23, x25, x23
        adc     x22, x24, x22
        adds    x23, x23, x26
        adc     x22, x22, xzr
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        ldp     x25, x26, [sp, #32]
        subs    x20, x20, x25
        sbc     x21, x21, x26
        sub     x25, x14, x19
        sub     x26, x1, x6
        mul     x27, x25, x26
        smulh   x25, x25, x26
        sub     x26, x15, x17
        sub     x28, x9, x7
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        adds    x26, x27, x27
        adc     x25, x25, x25
        sub     x27, x10, x13
        sub     x28, x5, x2
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        sub     x27, x11, x12
        sub     x28, x4, x3
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        adds    x26, x26, x20
        adc     x25, x25, x21
        ldr     x27, [sp, #632]
        mov     x28, #0x3ffffffffffffff0
        sub     x27, x28, x27, lsl #3
        adds    x23, x26, x23
        adc     x22, x25, x22
        adds    x23, x23, x27
        adc     x22, x22, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        stp     x24, x25, [x0, #88]
        ldp     x24, x25, [sp, #48]
        subs    x20, x20, x24
        sbc     x21, x21, x25
        sub     x24, x15, x19
        sub     x25, x1, x7
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x16, x17
        sub     x27, x9, x8
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x10, x14
        sub     x27, x6, x2
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x11, x13
        sub     x27, x5, x3
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x20
        adc     x24, x24, x21
        ldr     x26, [sp, #640]
        mov     x27, #0x3ffffffffffffff0
        sub     x26, x27, x26, lsl #3
        adds    x23, x25, x23
        adc     x22, x24, x22
        adds    x23, x23, x26
        adc     x22, x22, xzr
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        ldp     x25, x26, [sp, #64]
        subs    x20, x20, x25
        sbc     x21, x21, x26
        sub     x25, x16, x19
        sub     x26, x1, x8
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x26, x27, x27
        adc     x25, x25, x25
        sub     x27, x10, x15
        sub     x28, x7, x2
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        sub     x27, x11, x14
        sub     x28, x6, x3
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        sub     x27, x12, x13
        sub     x28, x5, x4
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        adds    x26, x26, x20
        adc     x25, x25, x21
        ldr     x27, [sp, #648]
        mov     x28, #0x3ffffffffffffff0
        sub     x27, x28, x27, lsl #3
        adds    x23, x26, x23
        adc     x22, x25, x22
        adds    x23, x23, x27
        adc     x22, x22, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        stp     x24, x25, [x0, #104]
        ldp     x24, x25, [sp, #80]
        subs    x20, x20, x24
        sbc     x21, x21, x25
        sub     x24, x17, x19
        sub     x25, x1, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x10, x16
        sub     x27, x8, x2
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x11, x15
        sub     x27, x7, x3
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x12, x14
        sub     x27, x6, x4
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x20
        adc     x24, x24, x21
        ldr     x26, [sp, #656]
        mov     x27, #0x3ffffffffffffff0
        sub     x26, x27, x26, lsl #3
        adds    x23, x25, x23
        adc     x22, x24, x22
        adds    x23, x23, x26
        adc     x22, x22, xzr
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        ldp     x25, x26, [sp, #96]
        subs    x20, x20, x25
        sbc     x21, x21, x26
        sub     x25, x10, x17
        sub     x26, x9, x2
        mul     x27, x25, x26
        smulh   x25, x25, x26
        sub     x26, x11, x16
        sub     x28, x8, x3
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        sub     x26, x12, x15
        sub     x28, x7, x4
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        sub     x14, x13, x14
        sub     x6, x6, x5
        mul     x26, x14, x6
        smulh   x6, x14, x6
        adds    x14, x27, x26
        adc     x6, x25, x6
        adds    x14, x14, x20
        adc     x6, x6, x21
        ldr     x25, [sp, #664]
        mov     x26, #0x3ffffffffffffff0
        sub     x25, x26, x25, lsl #3
        adds    x14, x14, x23
        adc     x6, x6, x22
        adds    x14, x14, x25
        adc     x6, x6, xzr
        and     x22, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x6, lsl #6
        lsr     x6, x6, #58
        stp     x24, x22, [x0, #120]
        ldp     x22, x23, [sp, #112]
        subs    x20, x20, x22
        sbc     x21, x21, x23
        sub     x10, x10, x19
        sub     x1, x1, x2
        mul     x2, x10, x1
        smulh   x1, x10, x1
        sub     x10, x11, x17
        sub     x3, x9, x3
        mul     x9, x10, x3
        smulh   x3, x10, x3
        adds    x2, x2, x9
        adc     x1, x1, x3
        sub     x3, x12, x16
        sub     x4, x8, x4
        mul     x8, x3, x4
        smulh   x3, x3, x4
        adds    x2, x2, x8
        adc     x1, x1, x3
        sub     x3, x13, x15
        sub     x4, x7, x5
        mul     x5, x3, x4
        smulh   x3, x3, x4
        adds    x2, x2, x5
        adc     x1, x1, x3
        adds    x2, x2, x20
        adc     x1, x1, x21
        ldr     x3, [sp, #672]
        mov     x4, #0x1ffffffffffffff0
        sub     x3, x4, x3, lsl #3
        adds    x2, x2, x14
        adc     x1, x1, x6
        adds    x2, x2, x3
        adc     x1, x1, xzr
        and     x3, x2, #0x1ffffffffffffff
        lsr     x2, x2, #57
        orr     x2, x2, x1, lsl #7
        lsr     x1, x1, #57
        ldp     x4, x5, [sp, #128]
        adds    x2, x4, x2
        adc     x1, xzr, x1
        and     x4, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x1, x2, x1, lsl #6
        add     x1, x5, x1
        stp     x4, x1, [x0, #72]
        str     x3, [x0, #136]

// Restore stack and registers

        CFI_INC_SP(992)
        CFI_STACKLOAD2(d14,d15,144)
        CFI_STACKLOAD2(d12,d13,128)
        CFI_STACKLOAD2(d10,d11,112)
        CFI_STACKLOAD2(d8,d9,96)
        CFI_STACKLOAD2(x29,x30,80)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,160)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_jdouble)

// Point addition p3 := p1 + p2 with p1, p2 and p3 in radix 2^58 Jacobian
// form, with the z = 0 cases handled as in p521_jadd_alt. The results are
// multiplexed on the stack and copied out at the end, so p3 may overlap
// p1 or p2 arbitrarily. Used only to build the table. Standard ARM ABI:
// X0 = p3, X1 = p1, X2 = p2.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_jadd)

        .balign 64
Lp521_jscalarmul_alt_jadd:
        CFI_START

// Save registers and make room on the stack for temporaries

        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_DEC_SP(688)

// Save the pointer arguments on the stack

        str     x0, [sp, #144]
        str     x1, [sp, #152]
        str     x2, [sp, #160]

// z1sq = z1^2

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        lsl     x9, x2, #1
        lsl     x10, x3, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x0, #1
        mul     x17, x1, x1
        umulh   x19, x1, x1
        mul     x20, x9, x16
        umulh   x21, x9, x16
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x10, x15
        umulh   x21, x10, x15
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x11, x14
        umulh   x21, x11, x14
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x12, x13
        umulh   x21, x12, x13
        adds    x17, x17, x20
        adc     x19, x19, x21
        and     x20, x17, #0x3ffffffffffffff
        lsr     x17, x17, #58
        orr     x17, x17, x19, lsl #6
        mul     x19, x6, x13
        umulh   x6, x6, x13
        mul     x21, x1, x9
        umulh   x9, x1, x9
        adds    x19, x19, x21
        adc     x6, x6, x9
        mul     x9, x10, x16
        umulh   x21, x10, x16
        adds    x9, x19, x9
        adc     x6, x6, x21
        mul     x19, x11, x15
        umulh   x21, x11, x15
        adds    x9, x9, x19
        adc     x6, x6, x21
        mul     x19, x12, x14
        umulh   x21, x12, x14
        adds    x9, x9, x19
        adc     x6, x6, x21
        adds    x9, x9, x17
        adc     x6, x6, xzr
        and     x17, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x6, x9, x6, lsl #6
        mul     x9, x2, x2
        umulh   x19, x2, x2
        mul     x21, x1, x10
        umulh   x22, x1, x10
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x9, x9, x21
        adc     x19, x19, x22
        adds    x6, x9, x6
        adc     x9, x19, xzr
        and     x19, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x9, lsl #6
        mul     x9, x7, x14
        umulh   x7, x7, x14
        mul     x21, x1, x11
        umulh   x22, x1, x11
        adds    x9, x9, x21
        adc     x7, x7, x22
        mul     x21, x2, x10
        umulh   x10, x2, x10
        adds    x9, x9, x21
        adc     x7, x7, x10
        mul     x10, x12, x16
        umulh   x21, x12, x16
        adds    x9, x9, x10
        adc     x7, x7, x21
        mul     x10, x13, x15
        umulh   x21, x13, x15
        adds    x9, x9, x10
        adc     x7, x7, x21
        adds    x6, x9, x6
        adc     x7, x7, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x19, x9, [sp, #336]
        mul     x7, x3, x3
        umulh   x9, x3, x3
        mul     x10, x1, x12
        umulh   x19, x1, x12
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x2, x11
        umulh   x19, x2, x11
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x13, x16
        umulh   x19, x13, x16
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x14, x15
        umulh   x19, x14, x15
        adds    x7, x7, x10
        adc     x9, x9, x19
        adds    x6, x7, x6
        adc     x7, x9, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x8, x15
        umulh   x8, x8, x15
        mul     x10, x1, x13
        umulh   x19, x1, x13
        adds    x7, x7, x10
        adc     x8, x8, x19
        mul     x10, x2, x12
        umulh   x19, x2, x12
        adds    x7, x7, x10
        adc     x8, x8, x19
        mul     x10, x3, x11
        umulh   x11, x3, x11
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x14, x16
        umulh   x11, x14, x16
        adds    x7, x7, x10
        adc     x8, x8, x11
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x9, x8, [sp, #352]
        mul     x7, x4, x4
        umulh   x8, x4, x4
        mul     x9, x1, x14
        umulh   x10, x1, x14
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x2, x13
        umulh   x10, x2, x13
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x3, x12
        umulh   x10, x3, x12
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x15, x16
        umulh   x10, x15, x16
        adds    x7, x7, x9
        adc     x8, x8, x10
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x0, x16
        umulh   x0, x0, x16
        mul     x9, x1, x15
        umulh   x10, x1, x15
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x2, x14
        umulh   x10, x2, x14
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x3, x13
        umulh   x10, x3, x13
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x4, x12
        umulh   x10, x4, x12
        adds    x7, x7, x9
        adc     x0, x0, x10
        adds    x6, x7, x6
        adc     x0, x0, xzr
        and     x7, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x0, x6, x0, lsl #6
        stp     x8, x7, [sp, #368]
        mul     x6, x5, x5
        umulh   x5, x5, x5
        mul     x7, x1, x16
        umulh   x1, x1, x16
        adds    x6, x6, x7
        adc     x1, x5, x1
        mul     x5, x2, x15
        umulh   x2, x2, x15
        adds    x5, x6, x5
        adc     x1, x1, x2
        mul     x2, x3, x14
        umulh   x3, x3, x14
        adds    x2, x5, x2
        adc     x1, x1, x3
        mul     x3, x4, x13
        umulh   x4, x4, x13
        adds    x2, x2, x3
        adc     x1, x1, x4
        adds    x0, x2, x0
        adc     x1, x1, xzr
        and     x2, x0, #0x1ffffffffffffff
        lsr     x0, x0, #57
        orr     x0, x0, x1, lsl #7
        add     x0, x20, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x17, x0
        stp     x1, x0, [sp, #320]
        str     x2, [sp, #384]

// z2sq = z2^2

        ldr     x0, [sp, #160]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        lsl     x9, x2, #1
        lsl     x10, x3, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x0, #1
        mul     x17, x1, x1
        umulh   x19, x1, x1
        mul     x20, x9, x16
        umulh   x21, x9, x16
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x10, x15
        umulh   x21, x10, x15
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x11, x14
        umulh   x21, x11, x14
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x12, x13
        umulh   x21, x12, x13
        adds    x17, x17, x20
        adc     x19, x19, x21
        and     x20, x17, #0x3ffffffffffffff
        lsr     x17, x17, #58
        orr     x17, x17, x19, lsl #6
        mul     x19, x6, x13
        umulh   x6, x6, x13
        mul     x21, x1, x9
        umulh   x9, x1, x9
        adds    x19, x19, x21
        adc     x6, x6, x9
        mul     x9, x10, x16
        umulh   x21, x10, x16
        adds    x9, x19, x9
        adc     x6, x6, x21
        mul     x19, x11, x15
        umulh   x21, x11, x15
        adds    x9, x9, x19
        adc     x6, x6, x21
        mul     x19, x12, x14
        umulh   x21, x12, x14
        adds    x9, x9, x19
        adc     x6, x6, x21
        adds    x9, x9, x17
        adc     x6, x6, xzr
        and     x17, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x6, x9, x6, lsl #6
        mul     x9, x2, x2
        umulh   x19, x2, x2
        mul     x21, x1, x10
        umulh   x22, x1, x10
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x9, x9, x21
        adc     x19, x19, x22
        adds    x6, x9, x6
        adc     x9, x19, xzr
        and     x19, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x9, lsl #6
        mul     x9, x7, x14
        umulh   x7, x7, x14
        mul     x21, x1, x11
        umulh   x22, x1, x11
        adds    x9, x9, x21
        adc     x7, x7, x22
        mul     x21, x2, x10
        umulh   x10, x2, x10
        adds    x9, x9, x21
        adc     x7, x7, x10
        mul     x10, x12, x16
        umulh   x21, x12, x16
        adds    x9, x9, x10
        adc     x7, x7, x21
        mul     x10, x13, x15
        umulh   x21, x13, x15
        adds    x9, x9, x10
        adc     x7, x7, x21
        adds    x6, x9, x6
        adc     x7, x7, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x19, x9, [sp, #192]
        mul     x7, x3, x3
        umulh   x9, x3, x3
        mul     x10, x1, x12
        umulh   x19, x1, x12
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x2, x11
        umulh   x19, x2, x11
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x13, x16
        umulh   x19, x13, x16
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x14, x15
        umulh   x19, x14, x15
        adds    x7, x7, x10
        adc     x9, x9, x19
        adds    x6, x7, x6
        adc     x7, x9, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x8, x15
        umulh   x8, x8, x15
        mul     x10, x1, x13
        umulh   x19, x1, x13
        adds    x7, x7, x10
        adc     x8, x8, x19
        mul     x10, x2, x12
        umulh   x19, x2, x12
        adds    x7, x7, x10
        adc     x8, x8, x19
        mul     x10, x3, x11
        umulh   x11, x3, x11
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x14, x16
        umulh   x11, x14, x16
        adds    x7, x7, x10
        adc     x8, x8, x11
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x9, x8, [sp, #208]
        mul     x7, x4, x4
        umulh   x8, x4, x4
        mul     x9, x1, x14
        umulh   x10, x1, x14
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x2, x13
        umulh   x10, x2, x13
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x3, x12
        umulh   x10, x3, x12
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x15, x16
        umulh   x10, x15, x16
        adds    x7, x7, x9
        adc     x8, x8, x10
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x0, x16
        umulh   x0, x0, x16
        mul     x9, x1, x15
        umulh   x10, x1, x15
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x2, x14
        umulh   x10, x2, x14
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x3, x13
        umulh   x10, x3, x13
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x4, x12
        umulh   x10, x4, x12
        adds    x7, x7, x9
        adc     x0, x0, x10
        adds    x6, x7, x6
        adc     x0, x0, xzr
        and     x7, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x0, x6, x0, lsl #6
        stp     x8, x7, [sp, #224]
        mul     x6, x5, x5
        umulh   x5, x5, x5
        mul     x7, x1, x16
        umulh   x1, x1, x16
        adds    x6, x6, x7
        adc     x1, x5, x1
        mul     x5, x2, x15
        umulh   x2, x2, x15
        adds    x5, x6, x5
        adc     x1, x1, x2
        mul     x2, x3, x14
        umulh   x3, x3, x14
        adds    x2, x5, x2
        adc     x1, x1, x3
        mul     x3, x4, x13
        umulh   x4, x4, x13
        adds    x2, x2, x3
        adc     x1, x1, x4
        adds    x0, x2, x0
        adc     x1, x1, xzr
        and     x2, x0, #0x1ffffffffffffff
        lsr     x0, x0, #57
        orr     x0, x0, x1, lsl #7
        add     x0, x20, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x17, x0
        stp     x1, x0, [sp, #176]
        str     x2, [sp, #240]

// y1a = z2 * y1

        ldr     x0, [sp, #160]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        ldr     x9, [sp, #152]
        ldp     x10, x11, [x9, #72]
        ldp     x12, x13, [x9, #88]
        ldp     x14, x15, [x9, #104]
        ldp     x16, x17, [x9, #120]
        ldr     x9, [x9, #136]
        mul     x19, x2, x11
        umulh   x20, x2, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x13
        umulh   x22, x4, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x14
        umulh   x22, x5, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x15
        umulh   x22, x6, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x16
        umulh   x22, x7, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x17
        umulh   x22, x8, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x9
        umulh   x22, x0, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x10
        umulh   x22, x1, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x2, x0
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x3, x8
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x7
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x6
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x3, x0
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x4, x8
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x2
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x4, x0
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x3
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x5, x0
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x4
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #408]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x6, x0
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x5
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x7, x0
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x6
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x5
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x4
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #424]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x8, x0
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x7
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x6
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x5
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x1, x8
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x2, x7
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x3, x6
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x5, x4, x5
        sub     x14, x14, x13
        mul     x24, x5, x14
        smulh   x5, x5, x14
        adds    x14, x25, x24
        adc     x5, x22, x5
        adds    x14, x14, x19
        adc     x5, x5, x20
        adds    x14, x14, x21
        adc     x5, x5, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x5, x14, x5, lsl #6
        stp     x23, x21, [sp, #440]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x1, x0
        sub     x1, x9, x10
        mul     x9, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x8
        sub     x2, x17, x11
        mul     x8, x1, x2
        smulh   x1, x1, x2
        adds    x2, x9, x8
        adc     x0, x0, x1
        sub     x1, x3, x7
        sub     x3, x16, x12
        mul     x7, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x7
        adc     x0, x0, x1
        sub     x1, x4, x6
        sub     x3, x15, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x5
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #392]
        str     x2, [sp, #456]

// y2a = z1 * y2

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        ldr     x9, [sp, #160]
        ldp     x10, x11, [x9, #72]
        ldp     x12, x13, [x9, #88]
        ldp     x14, x15, [x9, #104]
        ldp     x16, x17, [x9, #120]
        ldr     x9, [x9, #136]
        mul     x19, x2, x11
        umulh   x20, x2, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x13
        umulh   x22, x4, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x14
        umulh   x22, x5, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x15
        umulh   x22, x6, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x16
        umulh   x22, x7, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x17
        umulh   x22, x8, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x9
        umulh   x22, x0, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x10
        umulh   x22, x1, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x2, x0
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x3, x8
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x7
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x6
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x3, x0
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x4, x8
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x2
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x4, x0
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x3
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x5, x0
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x4
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #464
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x6, x0
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x5
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x7, x0
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x6
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x5
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x4
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #464
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x8, x0
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x7
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x6
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x5
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x1, x8
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x2, x7
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x3, x6
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x5, x4, x5
        sub     x14, x14, x13
        mul     x24, x5, x14
        smulh   x5, x5, x14
        adds    x14, x25, x24
        adc     x5, x22, x5
        adds    x14, x14, x19
        adc     x5, x5, x20
        adds    x14, x14, x21
        adc     x5, x5, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x5, x14, x5, lsl #6
        add     x14, sp, #464
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x1, x0
        sub     x1, x9, x10
        mul     x9, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x8
        sub     x2, x17, x11
        mul     x8, x1, x2
        smulh   x1, x1, x2
        adds    x2, x9, x8
        adc     x0, x0, x1
        sub     x1, x3, x7
        sub     x3, x16, x12
        mul     x7, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x7
        adc     x0, x0, x1
        sub     x1, x4, x6
        sub     x3, x15, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x5
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #464
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// u2 = z1sq * x2

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        ldr     x9, [sp, #160]
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x1, x11
        umulh   x20, x1, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x12
        umulh   x22, x2, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x13
        umulh   x22, x3, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x14
        umulh   x22, x4, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x15
        umulh   x22, x5, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x16
        umulh   x22, x6, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x17
        umulh   x22, x7, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x10
        umulh   x22, x0, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #536
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #536
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x14, x14, x13
        mul     x24, x4, x14
        smulh   x4, x4, x14
        adds    x14, x25, x24
        adc     x4, x22, x4
        adds    x14, x14, x19
        adc     x4, x4, x20
        adds    x14, x14, x21
        adc     x4, x4, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x4, x14, x4, lsl #6
        add     x14, sp, #536
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x10
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x17, x11
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x16, x12
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x15, x13
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #536
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// u1 = z2sq * x1

        ldp     x0, x1, [sp, #176]
        ldp     x2, x3, [sp, #192]
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #224]
        ldr     x8, [sp, #240]
        ldr     x9, [sp, #152]
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x1, x11
        umulh   x20, x1, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x12
        umulh   x22, x2, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x13
        umulh   x22, x3, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x14
        umulh   x22, x4, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x15
        umulh   x22, x5, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x16
        umulh   x22, x6, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x17
        umulh   x22, x7, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x10
        umulh   x22, x0, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #608
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #608
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x14, x14, x13
        mul     x24, x4, x14
        smulh   x4, x4, x14
        adds    x14, x25, x24
        adc     x4, x22, x4
        adds    x14, x14, x19
        adc     x4, x4, x20
        adds    x14, x14, x21
        adc     x4, x4, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x4, x14, x4, lsl #6
        add     x14, sp, #608
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x10
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x17, x11
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x16, x12
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x15, x13
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #608
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// s2 = z1sq * y2a

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        add     x9, sp, #464
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x1, x11
        umulh   x20, x1, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x12
        umulh   x22, x2, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x13
        umulh   x22, x3, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x14
        umulh   x22, x4, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x15
        umulh   x22, x5, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x16
        umulh   x22, x6, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x17
        umulh   x22, x7, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x10
        umulh   x22, x0, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #464
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #464
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x14, x14, x13
        mul     x24, x4, x14
        smulh   x4, x4, x14
        adds    x14, x25, x24
        adc     x4, x22, x4
        adds    x14, x14, x19
        adc     x4, x4, x20
        adds    x14, x14, x21
        adc     x4, x4, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x4, x14, x4, lsl #6
        add     x14, sp, #464
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x10
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x17, x11
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x16, x12
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x15, x13
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #464
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// s1 = z2sq * y1a

        ldp     x0, x1, [sp, #176]
        ldp     x2, x3, [sp, #192]
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #224]
        ldr     x8, [sp, #240]
        ldp     x9, x10, [sp, #392]
        ldp     x11, x12, [sp, #408]
        ldp     x13, x14, [sp, #424]
        ldp     x15, x16, [sp, #440]
        ldr     x17, [sp, #456]
        mul     x19, x1, x10
        umulh   x20, x1, x10
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x11
        umulh   x22, x2, x11
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x13
        umulh   x22, x4, x13
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x14
        umulh   x22, x5, x14
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x15
        umulh   x22, x6, x15
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x16
        umulh   x22, x7, x16
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x17
        umulh   x22, x8, x17
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x9
        umulh   x22, x0, x9
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x17, x10
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x16, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x15, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x14, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x17, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x16, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x15, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x10, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x17, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x15, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x11, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x17, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x12, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #408]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x17, x14
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x13, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x17, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x14, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #424]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x17, x16
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x15, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x16, x9
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x15, x10
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x14, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x13, x13, x12
        mul     x24, x4, x13
        smulh   x4, x4, x13
        adds    x13, x25, x24
        adc     x4, x22, x4
        adds    x13, x13, x19
        adc     x4, x4, x20
        adds    x13, x13, x21
        adc     x4, x4, xzr
        and     x21, x13, #0x3ffffffffffffff
        lsr     x13, x13, #58
        orr     x4, x13, x4, lsl #6
        stp     x23, x21, [sp, #440]
        ldp     x13, x21, [sp, #112]
        subs    x13, x19, x13
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x17, x9
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x16, x10
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x15, x11
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x14, x12
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x13
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #392]
        str     x2, [sp, #456]

// zz = h^2 where h = u2 - u1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #536
        add     x3, sp, #608
        ldp     x4, x5, [x2]
        ldp     x6, x7, [x3]
        add     x4, x4, x0
        sub     x4, x4, x6
        add     x5, x5, x0
        sub     x5, x5, x7
        ldp     x6, x7, [x2, #16]
        ldp     x8, x9, [x3, #16]
        add     x6, x6, x0
        sub     x6, x6, x8
        add     x7, x7, x0
        sub     x7, x7, x9
        ldp     x8, x9, [x2, #32]
        ldp     x10, x11, [x3, #32]
        add     x8, x8, x0
        sub     x8, x8, x10
        add     x9, x9, x0
        sub     x9, x9, x11
        ldp     x10, x11, [x2, #48]
        ldp     x12, x13, [x3, #48]
        add     x10, x10, x0
        sub     x10, x10, x12
        add     x0, x11, x0
        sub     x0, x0, x13
        ldr     x2, [x2, #64]
        ldr     x3, [x3, #64]
        add     x1, x2, x1
        sub     x1, x1, x3
        lsl     x2, x5, #1
        lsl     x3, x6, #1
        lsl     x11, x7, #1
        lsl     x12, x8, #1
        lsl     x13, x9, #1
        lsl     x14, x10, #1
        lsl     x15, x0, #1
        lsl     x16, x1, #1
        mul     x17, x4, x4
        umulh   x19, x4, x4
        mul     x20, x2, x16
        umulh   x21, x2, x16
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x3, x15
        umulh   x21, x3, x15
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x11, x14
        umulh   x21, x11, x14
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x12, x13
        umulh   x21, x12, x13
        adds    x17, x17, x20
        adc     x19, x19, x21
        and     x20, x17, #0x3ffffffffffffff
        lsr     x17, x17, #58
        orr     x17, x17, x19, lsl #6
        lsr     x19, x19, #58
        mul     x21, x9, x13
        umulh   x9, x9, x13
        mul     x22, x4, x2
        umulh   x2, x4, x2
        adds    x21, x21, x22
        adc     x2, x9, x2
        mul     x9, x3, x16
        umulh   x22, x3, x16
        adds    x9, x21, x9
        adc     x2, x2, x22
        mul     x21, x11, x15
        umulh   x22, x11, x15
        adds    x9, x9, x21
        adc     x2, x2, x22
        mul     x21, x12, x14
        umulh   x22, x12, x14
        adds    x9, x9, x21
        adc     x2, x2, x22
        adds    x9, x9, x17
        adc     x2, x2, x19
        and     x17, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x9, x9, x2, lsl #6
        lsr     x2, x2, #58
        mul     x19, x5, x5
        umulh   x21, x5, x5
        mul     x22, x4, x3
        umulh   x23, x4, x3
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x11, x16
        umulh   x23, x11, x16
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x12, x15
        umulh   x23, x12, x15
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x13, x14
        umulh   x23, x13, x14
        adds    x19, x19, x22
        adc     x21, x21, x23
        adds    x9, x19, x9
        adc     x2, x21, x2
        and     x19, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x9, x9, x2, lsl #6
        lsr     x2, x2, #58
        mul     x21, x10, x14
        umulh   x10, x10, x14
        mul     x22, x4, x11
        umulh   x23, x4, x11
        adds    x21, x21, x22
        adc     x10, x10, x23
        mul     x22, x5, x3
        umulh   x3, x5, x3
        adds    x21, x21, x22
        adc     x3, x10, x3
        mul     x10, x12, x16
        umulh   x22, x12, x16
        adds    x10, x21, x10
        adc     x3, x3, x22
        mul     x21, x13, x15
        umulh   x22, x13, x15
        adds    x10, x10, x21
        adc     x3, x3, x22
        adds    x9, x10, x9
        adc     x2, x3, x2
        and     x3, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x9, x9, x2, lsl #6
        lsr     x2, x2, #58
        stp     x19, x3, [sp, #336]
        mul     x3, x6, x6
        umulh   x10, x6, x6
        mul     x19, x4, x12
        umulh   x21, x4, x12
        adds    x3, x3, x19
        adc     x10, x10, x21
        mul     x19, x5, x11
        umulh   x21, x5, x11
        adds    x3, x3, x19
        adc     x10, x10, x21
        mul     x19, x13, x16
        umulh   x21, x13, x16
        adds    x3, x3, x19
        adc     x10, x10, x21
        mul     x19, x14, x15
        umulh   x21, x14, x15
        adds    x3, x3, x19
        adc     x10, x10, x21
        adds    x3, x3, x9
        adc     x2, x10, x2
        and     x9, x3, #0x3ffffffffffffff
        lsr     x3, x3, #58
        orr     x3, x3, x2, lsl #6
        lsr     x2, x2, #58
        mul     x10, x0, x15
        umulh   x0, x0, x15
        mul     x19, x4, x13
        umulh   x21, x4, x13
        adds    x10, x10, x19
        adc     x0, x0, x21
        mul     x19, x5, x12
        umulh   x21, x5, x12
        adds    x10, x10, x19
        adc     x0, x0, x21
        mul     x19, x6, x11
        umulh   x11, x6, x11
        adds    x10, x10, x19
        adc     x0, x0, x11
        mul     x11, x14, x16
        umulh   x19, x14, x16
        adds    x10, x10, x11
        adc     x0, x0, x19
        adds    x3, x10, x3
        adc     x0, x0, x2
        and     x2, x3, #0x3ffffffffffffff
        lsr     x3, x3, #58
        orr     x3, x3, x0, lsl #6
        lsr     x0, x0, #58
        stp     x9, x2, [sp, #352]
        mul     x2, x7, x7
        umulh   x9, x7, x7
        mul     x10, x4, x14
        umulh   x11, x4, x14
        adds    x2, x2, x10
        adc     x9, x9, x11
        mul     x10, x5, x13
        umulh   x11, x5, x13
        adds    x2, x2, x10
        adc     x9, x9, x11
        mul     x10, x6, x12
        umulh   x11, x6, x12
        adds    x2, x2, x10
        adc     x9, x9, x11
        mul     x10, x15, x16
        umulh   x11, x15, x16
        adds    x2, x2, x10
        adc     x9, x9, x11
        adds    x2, x2, x3
        adc     x0, x9, x0
        and     x3, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x0, lsl #6
        lsr     x0, x0, #58
        mul     x9, x1, x16
        umulh   x1, x1, x16
        mul     x10, x4, x15
        umulh   x11, x4, x15
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x5, x14
        umulh   x11, x5, x14
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x6, x13
        umulh   x11, x6, x13
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x7, x12
        umulh   x11, x7, x12
        adds    x9, x9, x10
        adc     x1, x1, x11
        adds    x2, x9, x2
        adc     x0, x1, x0
        and     x1, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x0, lsl #6
        lsr     x0, x0, #58
        stp     x3, x1, [sp, #368]
        mul     x1, x8, x8
        umulh   x3, x8, x8
        mul     x8, x4, x16
        umulh   x4, x4, x16
        adds    x1, x1, x8
        adc     x3, x3, x4
        mul     x4, x5, x15
        umulh   x5, x5, x15
        adds    x1, x1, x4
        adc     x3, x3, x5
        mul     x4, x6, x14
        umulh   x5, x6, x14
        adds    x1, x1, x4
        adc     x3, x3, x5
        mul     x4, x7, x13
        umulh   x5, x7, x13
        adds    x1, x1, x4
        adc     x3, x3, x5
        adds    x1, x1, x2
        adc     x0, x3, x0
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x1, x1, x0, lsl #7
        lsr     x0, x0, #57
        adds    x1, x20, x1
        adc     x0, xzr, x0
        and     x3, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x0, x1, x0, lsl #6
        add     x0, x17, x0
        stp     x3, x0, [sp, #320]
        str     x2, [sp, #384]

// zzx1 = zz * u1

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        add     x9, sp, #608
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x1, x11
        umulh   x20, x1, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x12
        umulh   x22, x2, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x13
        umulh   x22, x3, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x14
        umulh   x22, x4, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x15
        umulh   x22, x5, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x16
        umulh   x22, x6, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x17
        umulh   x22, x7, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x10
        umulh   x22, x0, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #192]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #208]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x14, x14, x13
        mul     x24, x4, x14
        smulh   x4, x4, x14
        adds    x14, x25, x24
        adc     x4, x22, x4
        adds    x14, x14, x19
        adc     x4, x4, x20
        adds    x14, x14, x21
        adc     x4, x4, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x4, x14, x4, lsl #6
        stp     x23, x21, [sp, #224]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x10
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x17, x11
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x16, x12
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x15, x13
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #176]
        str     x2, [sp, #240]

// zzx2 = zz * u2

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        add     x9, sp, #536
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x1, x11
        umulh   x20, x1, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x12
        umulh   x22, x2, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x13
        umulh   x22, x3, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x14
        umulh   x22, x4, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x15
        umulh   x22, x5, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x16
        umulh   x22, x6, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x17
        umulh   x22, x7, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x10
        umulh   x22, x0, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #264]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #280]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x14, x14, x13
        mul     x24, x4, x14
        smulh   x4, x4, x14
        adds    x14, x25, x24
        adc     x4, x22, x4
        adds    x14, x14, x19
        adc     x4, x4, x20
        adds    x14, x14, x21
        adc     x4, x4, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x4, x14, x4, lsl #6
        stp     x23, x21, [sp, #296]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x10
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x17, x11
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x16, x12
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x15, x13
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #248]
        str     x2, [sp, #312]

// x3 = r^2 - zzx1 - zzx2 where r = s2 - s1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #464
        ldp     x3, x4, [x2]
        ldp     x5, x6, [sp, #392]
        add     x3, x3, x0
        sub     x3, x3, x5
        add     x4, x4, x0
        sub     x4, x4, x6
        ldp     x5, x6, [x2, #16]
        ldp     x7, x8, [sp, #408]
        add     x5, x5, x0
        sub     x5, x5, x7
        add     x6, x6, x0
        sub     x6, x6, x8
        ldp     x7, x8, [x2, #32]
        ldp     x9, x10, [sp, #424]
        add     x7, x7, x0
        sub     x7, x7, x9
        add     x8, x8, x0
        sub     x8, x8, x10
        ldp     x9, x10, [x2, #48]
        ldp     x11, x12, [sp, #440]
        add     x9, x9, x0
        sub     x9, x9, x11
        add     x0, x10, x0
        sub     x0, x0, x12
        ldr     x2, [x2, #64]
        ldr     x10, [sp, #456]
        add     x1, x2, x1
        sub     x1, x1, x10
        lsl     x2, x4, #1
        lsl     x10, x5, #1
        lsl     x11, x6, #1
        lsl     x12, x7, #1
        lsl     x13, x8, #1
        lsl     x14, x9, #1
        lsl     x15, x0, #1
        lsl     x16, x1, #1
        mul     x17, x3, x3
        umulh   x19, x3, x3
        mul     x20, x2, x16
        umulh   x21, x2, x16
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x10, x15
        umulh   x21, x10, x15
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x11, x14
        umulh   x21, x11, x14
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x12, x13
        umulh   x21, x12, x13
        adds    x17, x17, x20
        adc     x19, x19, x21
        ldr     x20, [sp, #176]
        mov     x21, #0xffffffffffffffc
        sub     x20, x21, x20
        ldr     x21, [sp, #248]
        sub     x20, x20, x21
        adds    x17, x17, x20
        adc     x19, x19, xzr
        and     x20, x17, #0x3ffffffffffffff
        lsr     x17, x17, #58
        orr     x17, x17, x19, lsl #6
        lsr     x19, x19, #58
        mul     x21, x8, x13
        umulh   x8, x8, x13
        mul     x22, x3, x2
        umulh   x2, x3, x2
        adds    x21, x21, x22
        adc     x2, x8, x2
        mul     x8, x10, x16
        umulh   x22, x10, x16
        adds    x8, x21, x8
        adc     x2, x2, x22
        mul     x21, x11, x15
        umulh   x22, x11, x15
        adds    x8, x8, x21
        adc     x2, x2, x22
        mul     x21, x12, x14
        umulh   x22, x12, x14
        adds    x8, x8, x21
        adc     x2, x2, x22
        ldr     x21, [sp, #184]
        mov     x22, #0xffffffffffffffc
        sub     x21, x22, x21
        ldr     x22, [sp, #256]
        sub     x21, x21, x22
        adds    x8, x8, x17
        adc     x2, x2, x19
        adds    x8, x8, x21
        adc     x2, x2, xzr
        and     x17, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x2, lsl #6
        lsr     x2, x2, #58
        mul     x19, x4, x4
        umulh   x21, x4, x4
        mul     x22, x3, x10
        umulh   x23, x3, x10
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x11, x16
        umulh   x23, x11, x16
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x12, x15
        umulh   x23, x12, x15
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x13, x14
        umulh   x23, x13, x14
        adds    x19, x19, x22
        adc     x21, x21, x23
        ldr     x22, [sp, #192]
        mov     x23, #0xffffffffffffffc
        sub     x22, x23, x22
        ldr     x23, [sp, #264]
        sub     x22, x22, x23
        adds    x8, x19, x8
        adc     x2, x21, x2
        adds    x8, x8, x22
        adc     x2, x2, xzr
        and     x19, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x2, lsl #6
        lsr     x2, x2, #58
        mul     x21, x9, x14
        umulh   x9, x9, x14
        mul     x22, x3, x11
        umulh   x23, x3, x11
        adds    x21, x21, x22
        adc     x9, x9, x23
        mul     x22, x4, x10
        umulh   x10, x4, x10
        adds    x21, x21, x22
        adc     x9, x9, x10
        mul     x10, x12, x16
        umulh   x22, x12, x16
        adds    x10, x21, x10
        adc     x9, x9, x22
        mul     x21, x13, x15
        umulh   x22, x13, x15
        adds    x10, x10, x21
        adc     x9, x9, x22
        ldr     x21, [sp, #200]
        mov     x22, #0xffffffffffffffc
        sub     x21, x22, x21
        ldr     x22, [sp, #272]
        sub     x21, x21, x22
        adds    x8, x10, x8
        adc     x2, x9, x2
        adds    x8, x8, x21
        adc     x2, x2, xzr
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x2, lsl #6
        lsr     x2, x2, #58
        stp     x19, x9, [sp, #336]
        mul     x9, x5, x5
        umulh   x10, x5, x5
        mul     x19, x3, x12
        umulh   x21, x3, x12
        adds    x9, x9, x19
        adc     x10, x10, x21
        mul     x19, x4, x11
        umulh   x21, x4, x11
        adds    x9, x9, x19
        adc     x10, x10, x21
        mul     x19, x13, x16
        umulh   x21, x13, x16
        adds    x9, x9, x19
        adc     x10, x10, x21
        mul     x19, x14, x15
        umulh   x21, x14, x15
        adds    x9, x9, x19
        adc     x10, x10, x21
        ldr     x19, [sp, #208]
        mov     x21, #0xffffffffffffffc
        sub     x19, x21, x19
        ldr     x21, [sp, #280]
        sub     x19, x19, x21
        adds    x8, x9, x8
        adc     x2, x10, x2
        adds    x8, x8, x19
        adc     x2, x2, xzr
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x2, lsl #6
        lsr     x2, x2, #58
        mul     x10, x0, x15
        umulh   x0, x0, x15
        mul     x19, x3, x13
        umulh   x21, x3, x13
        adds    x10, x10, x19
        adc     x0, x0, x21
        mul     x19, x4, x12
        umulh   x21, x4, x12
        adds    x10, x10, x19
        adc     x0, x0, x21
        mul     x19, x5, x11
        umulh   x11, x5, x11
        adds    x10, x10, x19
        adc     x0, x0, x11
        mul     x11, x14, x16
        umulh   x19, x14, x16
        adds    x10, x10, x11
        adc     x0, x0, x19
        ldr     x11, [sp, #216]
        mov     x19, #0xffffffffffffffc
        sub     x11, x19, x11
        ldr     x19, [sp, #288]
        sub     x11, x11, x19
        adds    x8, x10, x8
        adc     x0, x0, x2
        adds    x2, x8, x11
        adc     x0, x0, xzr
        and     x8, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x0, lsl #6
        lsr     x0, x0, #58
        stp     x9, x8, [sp, #352]
        mul     x8, x6, x6
        umulh   x9, x6, x6
        mul     x10, x3, x14
        umulh   x11, x3, x14
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x4, x13
        umulh   x11, x4, x13
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x5, x12
        umulh   x11, x5, x12
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x15, x16
        umulh   x11, x15, x16
        adds    x8, x8, x10
        adc     x9, x9, x11
        ldr     x10, [sp, #224]
        mov     x11, #0xffffffffffffffc
        sub     x10, x11, x10
        ldr     x11, [sp, #296]
        sub     x10, x10, x11
        adds    x2, x8, x2
        adc     x0, x9, x0
        adds    x2, x2, x10
        adc     x0, x0, xzr
        and     x8, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x0, lsl #6
        lsr     x0, x0, #58
        mul     x9, x1, x16
        umulh   x1, x1, x16
        mul     x10, x3, x15
        umulh   x11, x3, x15
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x4, x14
        umulh   x11, x4, x14
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x5, x13
        umulh   x11, x5, x13
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x6, x12
        umulh   x11, x6, x12
        adds    x9, x9, x10
        adc     x1, x1, x11
        ldr     x10, [sp, #232]
        mov     x11, #0xffffffffffffffc
        sub     x10, x11, x10
        ldr     x11, [sp, #304]
        sub     x10, x10, x11
        adds    x2, x9, x2
        adc     x0, x1, x0
        adds    x1, x2, x10
        adc     x0, x0, xzr
        and     x2, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x1, x1, x0, lsl #6
        lsr     x0, x0, #58
        stp     x8, x2, [sp, #368]
        mul     x2, x7, x7
        umulh   x7, x7, x7
        mul     x8, x3, x16
        umulh   x3, x3, x16
        adds    x2, x2, x8
        adc     x3, x7, x3
        mul     x7, x4, x15
        umulh   x4, x4, x15
        adds    x2, x2, x7
        adc     x3, x3, x4
        mul     x4, x5, x14
        umulh   x5, x5, x14
        adds    x2, x2, x4
        adc     x3, x3, x5
        mul     x4, x6, x13
        umulh   x5, x6, x13
        adds    x2, x2, x4
        adc     x3, x3, x5
        ldr     x4, [sp, #240]
        mov     x5, #0x7fffffffffffffc
        sub     x4, x5, x4
        ldr     x5, [sp, #312]
        sub     x4, x4, x5
        adds    x1, x2, x1
        adc     x0, x3, x0
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x1, x1, x0, lsl #7
        lsr     x0, x0, #57
        adds    x1, x20, x1
        adc     x0, xzr, x0
        and     x3, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x0, x1, x0, lsl #6
        add     x0, x17, x0
        stp     x3, x0, [sp, #320]
        str     x2, [sp, #384]

// t1 = (zzx2 - zzx1) * s1 = h^3 * s1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        ldp     x2, x3, [sp, #248]
        ldp     x4, x5, [sp, #176]
        add     x2, x2, x0
        sub     x2, x2, x4
        add     x3, x3, x0
        sub     x3, x3, x5
        ldp     x4, x5, [sp, #264]
        ldp     x6, x7, [sp, #192]
        add     x4, x4, x0
        sub     x4, x4, x6
        add     x5, x5, x0
        sub     x5, x5, x7
        ldp     x6, x7, [sp, #280]
        ldp     x8, x9, [sp, #208]
        add     x6, x6, x0
        sub     x6, x6, x8
        add     x7, x7, x0
        sub     x7, x7, x9
        ldp     x8, x9, [sp, #296]
        ldp     x10, x11, [sp, #224]
        add     x8, x8, x0
        sub     x8, x8, x10
        add     x0, x9, x0
        sub     x0, x0, x11
        ldr     x9, [sp, #312]
        ldr     x10, [sp, #240]
        add     x1, x9, x1
        sub     x1, x1, x10
        ldp     x9, x10, [sp, #392]
        ldp     x11, x12, [sp, #408]
        ldp     x13, x14, [sp, #424]
        ldp     x15, x16, [sp, #440]
        ldr     x17, [sp, #456]
        mul     x19, x3, x10
        umulh   x20, x3, x10
        stp     x19, x20, [sp, #0]
        mul     x21, x4, x11
        umulh   x22, x4, x11
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x12
        umulh   x22, x5, x12
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x13
        umulh   x22, x6, x13
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x14
        umulh   x22, x7, x14
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x15
        umulh   x22, x8, x15
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x16
        umulh   x22, x0, x16
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x17
        umulh   x22, x1, x17
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x2, x9
        umulh   x22, x2, x9
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x3, x1
        sub     x22, x17, x10
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x4, x0
        sub     x24, x16, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x8
        sub     x24, x15, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x6, x7
        sub     x24, x14, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x1
        sub     x24, x17, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x0
        sub     x26, x16, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x15, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x2, x3
        sub     x26, x10, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x1
        sub     x23, x17, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x0
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x15, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x2, x4
        sub     x25, x11, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x1
        sub     x24, x17, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x7, x0
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x2, x5
        sub     x26, x12, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x4
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #264]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x1
        sub     x23, x17, x14
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x8, x0
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x2, x6
        sub     x25, x13, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x5
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x8, x1
        sub     x24, x17, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x2, x7
        sub     x26, x14, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x6
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x4, x5
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #280]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x0, x1
        sub     x23, x17, x16
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x2, x8
        sub     x25, x15, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x7
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x0
        sub     x24, x16, x9
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x8
        sub     x26, x15, x10
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x7
        sub     x26, x14, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x6, x5, x6
        sub     x13, x13, x12
        mul     x24, x6, x13
        smulh   x6, x6, x13
        adds    x13, x25, x24
        adc     x6, x22, x6
        adds    x13, x13, x19
        adc     x6, x6, x20
        adds    x13, x13, x21
        adc     x6, x6, xzr
        and     x21, x13, #0x3ffffffffffffff
        lsr     x13, x13, #58
        orr     x6, x13, x6, lsl #6
        stp     x23, x21, [sp, #296]
        ldp     x13, x21, [sp, #112]
        subs    x13, x19, x13
        sbc     x19, x20, x21
        sub     x1, x2, x1
        sub     x2, x17, x9
        mul     x9, x1, x2
        smulh   x1, x1, x2
        sub     x0, x3, x0
        sub     x2, x16, x10
        mul     x3, x0, x2
        smulh   x0, x0, x2
        adds    x2, x9, x3
        adc     x0, x1, x0
        sub     x1, x4, x8
        sub     x3, x15, x11
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        sub     x1, x5, x7
        sub     x3, x14, x12
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x13
        adc     x0, x0, x19
        adds    x1, x1, x6
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #248]
        str     x2, [sp, #312]

// hz1 = h * z1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #536
        add     x3, sp, #608
        ldp     x4, x5, [x2]
        ldp     x6, x7, [x3]
        add     x4, x4, x0
        sub     x4, x4, x6
        add     x5, x5, x0
        sub     x5, x5, x7
        ldp     x6, x7, [x2, #16]
        ldp     x8, x9, [x3, #16]
        add     x6, x6, x0
        sub     x6, x6, x8
        add     x7, x7, x0
        sub     x7, x7, x9
        ldp     x8, x9, [x2, #32]
        ldp     x10, x11, [x3, #32]
        add     x8, x8, x0
        sub     x8, x8, x10
        add     x9, x9, x0
        sub     x9, x9, x11
        ldp     x10, x11, [x2, #48]
        ldp     x12, x13, [x3, #48]
        add     x10, x10, x0
        sub     x10, x10, x12
        add     x0, x11, x0
        sub     x0, x0, x13
        ldr     x2, [x2, #64]
        ldr     x3, [x3, #64]
        add     x1, x2, x1
        sub     x1, x1, x3
        ldr     x2, [sp, #152]
        ldp     x3, x11, [x2, #144]
        ldp     x12, x13, [x2, #160]
        ldp     x14, x15, [x2, #176]
        ldp     x16, x17, [x2, #192]
        ldr     x2, [x2, #208]
        mul     x19, x5, x11
        umulh   x20, x5, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x6, x12
        umulh   x22, x6, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x13
        umulh   x22, x7, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x14
        umulh   x22, x8, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x9, x15
        umulh   x22, x9, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x10, x16
        umulh   x22, x10, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x17
        umulh   x22, x0, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x2
        umulh   x22, x1, x2
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x3
        umulh   x22, x4, x3
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x5, x1
        sub     x22, x2, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x6, x0
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x7, x10
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x8, x9
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x1
        sub     x24, x2, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x7, x0
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x8, x10
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x4, x5
        sub     x26, x11, x3
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x1
        sub     x23, x2, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x8, x0
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x9, x10
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x4, x6
        sub     x25, x12, x3
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x8, x1
        sub     x24, x2, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x9, x0
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x4, x7
        sub     x26, x13, x3
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x5, x6
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #536
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x9, x1
        sub     x23, x2, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x10, x0
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x4, x8
        sub     x25, x14, x3
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x5, x7
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x10, x1
        sub     x24, x2, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x4, x9
        sub     x26, x15, x3
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x5, x8
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x6, x7
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #536
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x0, x1
        sub     x23, x2, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x4, x10
        sub     x25, x16, x3
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x5, x9
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x6, x8
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x0
        sub     x24, x17, x3
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x10
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x6, x9
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x8, x7, x8
        sub     x14, x14, x13
        mul     x24, x8, x14
        smulh   x8, x8, x14
        adds    x14, x25, x24
        adc     x8, x22, x8
        adds    x14, x14, x19
        adc     x8, x8, x20
        adds    x14, x14, x21
        adc     x8, x8, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x8, x14, x8, lsl #6
        add     x14, sp, #536
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x1, x4, x1
        sub     x2, x2, x3
        mul     x3, x1, x2
        smulh   x1, x1, x2
        sub     x0, x5, x0
        sub     x2, x17, x11
        mul     x4, x0, x2
        smulh   x0, x0, x2
        adds    x2, x3, x4
        adc     x0, x1, x0
        sub     x1, x6, x10
        sub     x3, x16, x12
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        sub     x1, x7, x9
        sub     x3, x15, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x8
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #536
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// z3 = hz1 * z2

        add     x0, sp, #536
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        ldr     x9, [sp, #160]
        ldp     x10, x11, [x9, #144]
        ldp     x12, x13, [x9, #160]
        ldp     x14, x15, [x9, #176]
        ldp     x16, x17, [x9, #192]
        ldr     x9, [x9, #208]
        mul     x19, x2, x11
        umulh   x20, x2, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x13
        umulh   x22, x4, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x14
        umulh   x22, x5, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x15
        umulh   x22, x6, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x16
        umulh   x22, x7, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x17
        umulh   x22, x8, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x9
        umulh   x22, x0, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x10
        umulh   x22, x1, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x2, x0
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x3, x8
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x7
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x6
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x3, x0
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x4, x8
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x2
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x4, x0
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x3
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x5, x0
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x4
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #608
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x6, x0
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x5
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x7, x0
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x6
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x5
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x4
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #608
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x8, x0
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x7
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x6
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x5
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x1, x8
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x2, x7
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x3, x6
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x5, x4, x5
        sub     x14, x14, x13
        mul     x24, x5, x14
        smulh   x5, x5, x14
        adds    x14, x25, x24
        adc     x5, x22, x5
        adds    x14, x14, x19
        adc     x5, x5, x20
        adds    x14, x14, x21
        adc     x5, x5, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x5, x14, x5, lsl #6
        add     x14, sp, #608
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x1, x0
        sub     x1, x9, x10
        mul     x9, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x8
        sub     x2, x17, x11
        mul     x8, x1, x2
        smulh   x1, x1, x2
        adds    x2, x9, x8
        adc     x0, x0, x1
        sub     x1, x3, x7
        sub     x3, x16, x12
        mul     x7, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x7
        adc     x0, x0, x1
        sub     x1, x4, x6
        sub     x3, x15, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x5
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #608
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// y3 = r * (zzx1 - x3) - t1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #464
        ldp     x3, x4, [x2]
        ldp     x5, x6, [sp, #392]
        add     x3, x3, x0
        sub     x3, x3, x5
        add     x4, x4, x0
        sub     x4, x4, x6
        ldp     x5, x6, [x2, #16]
        ldp     x7, x8, [sp, #408]
        add     x5, x5, x0
        sub     x5, x5, x7
        add     x6, x6, x0
        sub     x6, x6, x8
        ldp     x7, x8, [x2, #32]
        ldp     x9, x10, [sp, #424]
        add     x7, x7, x0
        sub     x7, x7, x9
        add     x8, x8, x0
        sub     x8, x8, x10
        ldp     x9, x10, [x2, #48]
        ldp     x11, x12, [sp, #440]
        add     x9, x9, x0
        sub     x9, x9, x11
        add     x0, x10, x0
        sub     x0, x0, x12
        ldr     x2, [x2, #64]
        ldr     x10, [sp, #456]
        add     x1, x2, x1
        sub     x1, x1, x10
        mov     x2, #0x7fffffffffffffe
        mov     x10, #0x3fffffffffffffe
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #320]
        add     x11, x11, x2
        sub     x11, x11, x13
        add     x12, x12, x2
        sub     x12, x12, x14
        ldp     x13, x14, [sp, #192]
        ldp     x15, x16, [sp, #336]
        add     x13, x13, x2
        sub     x13, x13, x15
        add     x14, x14, x2
        sub     x14, x14, x16
        ldp     x15, x16, [sp, #208]
        ldp     x17, x19, [sp, #352]
        add     x15, x15, x2
        sub     x15, x15, x17
        add     x16, x16, x2
        sub     x16, x16, x19
        ldp     x17, x19, [sp, #224]
        ldp     x20, x21, [sp, #368]
        add     x17, x17, x2
        sub     x17, x17, x20
        add     x2, x19, x2
        sub     x2, x2, x21
        ldr     x19, [sp, #240]
        ldr     x20, [sp, #384]
        add     x10, x19, x10
        sub     x10, x10, x20
        mul     x19, x4, x12
        umulh   x20, x4, x12
        stp     x19, x20, [sp, #0]
        mul     x21, x5, x13
        umulh   x22, x5, x13
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x14
        umulh   x22, x6, x14
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x15
        umulh   x22, x7, x15
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x16
        umulh   x22, x8, x16
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x9, x17
        umulh   x22, x9, x17
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x2
        umulh   x22, x0, x2
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x10
        umulh   x22, x1, x10
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x11
        umulh   x22, x3, x11
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x4, x1
        sub     x22, x10, x12
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x5, x0
        sub     x24, x2, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x6, x9
        sub     x24, x17, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x7, x8
        sub     x24, x16, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        ldr     x23, [sp, #248]
        mov     x24, #0x7fffffffffffffe
        sub     x23, x24, x23
        adds    x22, x22, x23
        adc     x21, x21, xzr
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        ldp     x24, x25, [sp, #0]
        subs    x19, x19, x24
        sbc     x20, x20, x25
        sub     x24, x5, x1
        sub     x25, x10, x13
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x6, x0
        sub     x27, x2, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x25, x7, x9
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x3, x4
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x19
        adc     x24, x24, x20
        ldr     x26, [sp, #256]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        adds    x22, x25, x22
        adc     x21, x24, x21
        adds    x22, x22, x26
        adc     x21, x21, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        stp     x23, x24, [sp, #128]
        ldp     x23, x24, [sp, #16]
        subs    x19, x19, x23
        sbc     x20, x20, x24
        sub     x23, x6, x1
        sub     x24, x10, x14
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x7, x0
        sub     x26, x2, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x5
        sub     x26, x13, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x19
        adc     x23, x23, x20
        ldr     x25, [sp, #264]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        adds    x22, x24, x22
        adc     x21, x23, x21
        adds    x22, x22, x25
        adc     x21, x21, xzr
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        ldp     x24, x25, [sp, #32]
        subs    x19, x19, x24
        sbc     x20, x20, x25
        sub     x24, x7, x1
        sub     x25, x10, x15
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x8, x0
        sub     x27, x2, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x3, x6
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x4, x5
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x19
        adc     x24, x24, x20
        ldr     x26, [sp, #272]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        adds    x22, x25, x22
        adc     x21, x24, x21
        adds    x22, x22, x26
        adc     x21, x21, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        add     x25, sp, #536
        stp     x23, x24, [x25, #16]
        ldp     x23, x24, [sp, #48]
        subs    x19, x19, x23
        sbc     x20, x20, x24
        sub     x23, x8, x1
        sub     x24, x10, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x9, x0
        sub     x26, x2, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x7
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x6
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x19
        adc     x23, x23, x20
        ldr     x25, [sp, #280]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        adds    x22, x24, x22
        adc     x21, x23, x21
        adds    x22, x22, x25
        adc     x21, x21, xzr
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        ldp     x24, x25, [sp, #64]
        subs    x19, x19, x24
        sbc     x20, x20, x25
        sub     x24, x9, x1
        sub     x25, x10, x17
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x3, x8
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x4, x7
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x5, x6
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x19
        adc     x24, x24, x20
        ldr     x26, [sp, #288]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        adds    x22, x25, x22
        adc     x21, x24, x21
        adds    x22, x22, x26
        adc     x21, x21, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        add     x25, sp, #536
        stp     x23, x24, [x25, #32]
        ldp     x23, x24, [sp, #80]
        subs    x19, x19, x23
        sbc     x20, x20, x24
        sub     x23, x0, x1
        sub     x24, x10, x2
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x9
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x8
        sub     x26, x16, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x5, x7
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x19
        adc     x23, x23, x20
        ldr     x25, [sp, #296]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        adds    x22, x24, x22
        adc     x21, x23, x21
        adds    x22, x22, x25
        adc     x21, x21, xzr
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        ldp     x24, x25, [sp, #96]
        subs    x19, x19, x24
        sbc     x20, x20, x25
        sub     x24, x3, x0
        sub     x25, x2, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x4, x9
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x25, x5, x8
        sub     x27, x16, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x7, x6, x7
        sub     x15, x15, x14
        mul     x25, x7, x15
        smulh   x7, x7, x15
        adds    x15, x26, x25
        adc     x7, x24, x7
        adds    x15, x15, x19
        adc     x7, x7, x20
        ldr     x24, [sp, #304]
        mov     x25, #0x7fffffffffffffe
        sub     x24, x25, x24
        adds    x15, x15, x22
        adc     x7, x7, x21
        adds    x15, x15, x24
        adc     x7, x7, xzr
        and     x21, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x15, x15, x7, lsl #6
        lsr     x7, x7, #58
        add     x22, sp, #536
        stp     x23, x21, [x22, #48]
        ldp     x21, x22, [sp, #112]
        subs    x19, x19, x21
        sbc     x20, x20, x22
        sub     x1, x3, x1
        sub     x3, x10, x11
        mul     x10, x1, x3
        smulh   x1, x1, x3
        sub     x0, x4, x0
        sub     x2, x2, x12
        mul     x3, x0, x2
        smulh   x0, x0, x2
        adds    x2, x10, x3
        adc     x0, x1, x0
        sub     x1, x5, x9
        sub     x3, x17, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        sub     x1, x6, x8
        sub     x3, x16, x14
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x19
        adc     x0, x0, x20
        ldr     x2, [sp, #312]
        mov     x3, #0x3fffffffffffffe
        sub     x2, x3, x2
        adds    x1, x1, x15
        adc     x0, x0, x7
        adds    x1, x1, x2
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x1, x1, x0, lsl #7
        lsr     x0, x0, #57
        ldp     x3, x4, [sp, #128]
        adds    x1, x3, x1
        adc     x0, xzr, x0
        and     x3, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x0, x1, x0, lsl #6
        add     x0, x4, x0
        add     x1, sp, #536
        stp     x3, x0, [x1]
        str     x2, [x1, #64]

// Test whether z1 = 0 and whether z2 = 0 (mod p_521) and multiplex x3, y3
// and z3 with p1 and p2 into the stack: the result is p1 if z2 = 0 and
// z1 != 0, p2 if z1 = 0 and z2 != 0, else the computed sum

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        orr     x9, x1, x2
        orr     x10, x3, x4
        orr     x11, x5, x6
        orr     x12, x7, x8
        orr     x9, x9, x10
        orr     x10, x11, x12
        orr     x9, x9, x10
        orr     x9, x9, x0
        and     x1, x1, x2
        and     x2, x3, x4
        and     x3, x5, x6
        and     x4, x7, x8
        and     x1, x1, x2
        and     x2, x3, x4
        and     x1, x1, x2
        eor     x1, x1, #0x3ffffffffffffff
        eor     x0, x0, #0x1ffffffffffffff
        orr     x0, x1, x0
        cmp     x9, #0
        ccmp    x0, #0, #4, ne
        cset    x0, ne
        ldr     x1, [sp, #160]
        ldp     x2, x3, [x1, #144]
        ldp     x4, x5, [x1, #160]
        ldp     x6, x7, [x1, #176]
        ldp     x8, x9, [x1, #192]
        ldr     x1, [x1, #208]
        orr     x10, x2, x3
        orr     x11, x4, x5
        orr     x12, x6, x7
        orr     x13, x8, x9
        orr     x10, x10, x11
        orr     x11, x12, x13
        orr     x10, x10, x11
        orr     x10, x10, x1
        and     x2, x2, x3
        and     x3, x4, x5
        and     x4, x6, x7
        and     x5, x8, x9
        and     x2, x2, x3
        and     x3, x4, x5
        and     x2, x2, x3
        eor     x2, x2, #0x3ffffffffffffff
        eor     x1, x1, #0x1ffffffffffffff
        orr     x1, x2, x1
        cmp     x10, #0
        ccmp    x1, #0, #4, ne
        cset    x1, ne
        cmp     x1, x0
        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        ldr     x9, [sp, #152]
        ldr     x10, [sp, #160]
        ldp     x11, x12, [x9]
        ldp     x13, x14, [x10]
        csel    x0, x11, x0, lo
        csel    x0, x13, x0, hi
        csel    x1, x12, x1, lo
        csel    x1, x14, x1, hi
        stp     x0, x1, [sp, #320]
        ldp     x0, x1, [x9, #16]
        ldp     x11, x12, [x10, #16]
        csel    x0, x0, x2, lo
        csel    x0, x11, x0, hi
        csel    x1, x1, x3, lo
        csel    x1, x12, x1, hi
        stp     x0, x1, [sp, #336]
        ldp     x0, x1, [x9, #32]
        ldp     x2, x3, [x10, #32]
        csel    x0, x0, x4, lo
        csel    x0, x2, x0, hi
        csel    x1, x1, x5, lo
        csel    x1, x3, x1, hi
        stp     x0, x1, [sp, #352]
        ldp     x0, x1, [x9, #48]
        ldp     x2, x3, [x10, #48]
        csel    x0, x0, x6, lo
        csel    x0, x2, x0, hi
        csel    x1, x1, x7, lo
        csel    x1, x3, x1, hi
        stp     x0, x1, [sp, #368]
        ldr     x0, [x9, #64]
        ldr     x1, [x10, #64]
        csel    x0, x0, x8, lo
        csel    x0, x1, x0, hi
        str     x0, [sp, #384]
        add     x0, sp, #536
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        ldr     x9, [sp, #152]
        ldr     x10, [sp, #160]
        add     x11, sp, #536
        ldp     x12, x13, [x9, #72]
        ldp     x14, x15, [x10, #72]
        csel    x1, x12, x1, lo
        csel    x1, x14, x1, hi
        csel    x2, x13, x2, lo
        csel    x2, x15, x2, hi
        stp     x1, x2, [x11]
        ldp     x1, x2, [x9, #88]
        ldp     x12, x13, [x10, #88]
        csel    x1, x1, x3, lo
        csel    x1, x12, x1, hi
        csel    x2, x2, x4, lo
        csel    x2, x13, x2, hi
        stp     x1, x2, [x11, #16]
        ldp     x1, x2, [x9, #104]
        ldp     x3, x4, [x10, #104]
        csel    x1, x1, x5, lo
        csel    x1, x3, x1, hi
        csel    x2, x2, x6, lo
        csel    x2, x4, x2, hi
        stp     x1, x2, [x11, #32]
        ldp     x1, x2, [x9, #120]
        ldp     x3, x4, [x10, #120]
        csel    x1, x1, x7, lo
        csel    x1, x3, x1, hi
        csel    x2, x2, x8, lo
        csel    x2, x4, x2, hi
        stp     x1, x2, [x11, #48]
        ldr     x1, [x9, #136]
        ldr     x2, [x10, #136]
        csel    x0, x1, x0, lo
        csel    x0, x2, x0, hi
        str     x0, [x11, #64]
        add     x0, sp, #608
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        ldr     x9, [sp, #152]
        ldr     x10, [sp, #160]
        add     x11, sp, #608
        ldp     x12, x13, [x9, #144]
        ldp     x14, x15, [x10, #144]
        csel    x1, x12, x1, lo
        csel    x1, x14, x1, hi
        csel    x2, x13, x2, lo
        csel    x2, x15, x2, hi
        stp     x1, x2, [x11]
        ldp     x1, x2, [x9, #160]
        ldp     x12, x13, [x10, #160]
        csel    x1, x1, x3, lo
        csel    x1, x12, x1, hi
        csel    x2, x2, x4, lo
        csel    x2, x13, x2, hi
        stp     x1, x2, [x11, #16]
        ldp     x1, x2, [x9, #176]
        ldp     x3, x4, [x10, #176]
        csel    x1, x1, x5, lo
        csel    x1, x3, x1, hi
        csel    x2, x2, x6, lo
        csel    x2, x4, x2, hi
        stp     x1, x2, [x11, #32]
        ldp     x1, x2, [x9, #192]
        ldp     x3, x4, [x10, #192]
        csel    x1, x1, x7, lo
        csel    x1, x3, x1, hi
        csel    x2, x2, x8, lo
        csel    x2, x4, x2, hi
        stp     x1, x2, [x11, #48]
        ldr     x1, [x9, #208]
        ldr     x2, [x10, #208]
        csel    x0, x1, x0, lo
        csel    x0, x2, x0, hi
        str     x0, [x11, #64]

// Copy the result to p3. All reads of p1 and p2 are done by now, so p3
// may overlap p1 or p2 arbitrarily.

        ldr     x0, [sp, #144]
        ldp     x1, x2, [sp, #320]
        stp     x1, x2, [x0]
        ldp     x1, x2, [sp, #336]
        stp     x1, x2, [x0, #16]
        ldp     x1, x2, [sp, #352]
        stp     x1, x2, [x0, #32]
        ldp     x1, x2, [sp, #368]
        stp     x1, x2, [x0, #48]
        ldr     x1, [sp, #384]
        str     x1, [x0, #64]
        add     x1, sp, #536
        ldp     x2, x3, [x1]
        stp     x2, x3, [x0, #72]
        ldp     x2, x3, [x1, #16]
        stp     x2, x3, [x0, #88]
        ldp     x2, x3, [x1, #32]
        stp     x2, x3, [x0, #104]
        ldp     x2, x3, [x1, #48]
        stp     x2, x3, [x0, #120]
        ldr     x1, [x1, #64]
        str     x1, [x0, #136]
        add     x1, sp, #608
        ldp     x2, x3, [x1]
        stp     x2, x3, [x0, #144]
        ldp     x2, x3, [x1, #16]
        stp     x2, x3, [x0, #160]
        ldp     x2, x3, [x1, #32]
        stp     x2, x3, [x0, #176]
        ldp     x2, x3, [x1, #48]
        stp     x2, x3, [x0, #192]
        ldr     x1, [x1, #64]
        str     x1, [x0, #208]

// Restore stack and registers

        CFI_INC_SP(688)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_jadd)

// Mixed point addition p3 := p1 + p2 with p1 and p3 in radix 2^58
// Jacobian form and p2 = (x2,y2) affine, saturated and reduced mod p_521,
// where p2 = (0,0) stands for the point at infinity and gives exactly p1.
// Otherwise if z1 = 0 (mod p_521) the result is (x2,y2,1), as in
// p521_jmixadd_alt. p3 may overlap p1 or p2 arbitrarily. As in the doubling,
// two of the squarings are done as a pair in the vector unit, interleaved
// with scalar code. Interleaved with the first part of the scalar code, the
// vector unit also does the constant-time selection of the table entry for
// the next digit of the main loop: given the 16-entry affine table "tab" at
// X3 and the absolute value 0 <= |d| <= 16 of the digit in both 64-bit lanes
// of V27, it writes the entry |d| * P, or (0,0) if |d| = 0, to X3 + 7136
// (which must not overlap p1, p2 or p3). Standard ARM ABI except for this
// vector argument: X0 = p3, X1 = p1, X2 = p2, X3 = table.
//
// The field operations, all mod p_521, which the code interleaves:
//
//   z1sq = z1^2
//   y2a = z1 * y2
//   u2 = z1sq * x2
//   s2 = z1sq * y2a
//   h = u2 - x1 and r = s2 - y1
//   zz = h^2 and rr = r^2 (vector pair)
//   z3 = h * z1
//   zzx1 = zz * x1
//   zzx2 = zz * u2
//   x3 = rr - zzx1 - zzx2
//   t1 = (zzx2 - zzx1) * y1 = h^3 * y1
//   y3 = r * (zzx1 - x3) - t1
//
// followed by the multiplexing of the results for z1 = 0 (mod p_521) and
// p2 = (0,0) on the stack and the copy to p3.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_jmixadd)

        .balign 64
Lp521_jscalarmul_alt_jmixadd:
        CFI_START

// Save registers and make room on the stack for temporaries

        CFI_PUSH2N(x19,x20,160)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_STACKSAVE2X(x29,x30,80,88)
        CFI_STACKSAVE2X(d8,d9,96,104)
        CFI_STACKSAVE2X(d10,d11,112,120)
        CFI_STACKSAVE2X(d12,d13,128,136)
        CFI_STACKSAVE2X(d14,d15,144,152)
        CFI_DEC_SP(1216)

        movi    v26.2d, #0
        str     x0, [sp, #144]
        str     x1, [sp, #152]
        str     x2, [sp, #160]
        ldr     x0, [sp, #160]
        movi    v28.2d, #0xff
        ldp     x1, x2, [x0]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #32]
        ldp     x8, x9, [x0, #48]
        ldr     x0, [x0, #64]
        ushr    v28.2d, v28.2d, #7
        and     x10, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x1, x1, x2, lsl #6
        and     x1, x1, #0x3ffffffffffffff
        movi    v16.2d, #0
        lsr     x2, x2, #52
        orr     x2, x2, x4, lsl #12
        and     x2, x2, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        movi    v17.2d, #0
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        movi    v18.2d, #0
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        movi    v19.2d, #0
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        movi    v20.2d, #0
        lsr     x9, x9, #16
        orr     x0, x9, x0, lsl #48
        add     x9, sp, #608
        stp     x10, x1, [x9]
        stp     x2, x4, [x9, #16]
        movi    v21.2d, #0
        stp     x5, x6, [x9, #32]
        stp     x7, x8, [x9, #48]
        str     x0, [x9, #64]
        ldr     x0, [sp, #160]
        movi    v22.2d, #0
        ldp     x1, x2, [x0, #72]
        ldp     x4, x5, [x0, #88]
        ldp     x6, x7, [x0, #104]
        ldp     x8, x9, [x0, #120]
        ldr     x0, [x0, #136]
        movi    v23.2d, #0
        and     x10, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x1, x1, x2, lsl #6
        and     x1, x1, #0x3ffffffffffffff
        movi    v24.2d, #0
        lsr     x2, x2, #52
        orr     x2, x2, x4, lsl #12
        and     x2, x2, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        cmhi    v25.2d, v27.2d, v26.2d
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        add     v26.2d, v26.2d, v28.2d
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        ldr     q0, [x3, #0]
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        ldr     q1, [x3, #16]
        lsr     x9, x9, #16
        orr     x0, x9, x0, lsl #48
        add     x9, sp, #680
        stp     x10, x1, [x9]
        stp     x2, x4, [x9, #16]
        ldr     q2, [x3, #32]
        stp     x5, x6, [x9, #32]
        stp     x7, x8, [x9, #48]
        str     x0, [x9, #64]
        ldr     x0, [sp, #152]
        ldr     q3, [x3, #48]
        ldp     x1, x2, [x0, #144]
        ldp     x4, x5, [x0, #160]
        ldp     x6, x7, [x0, #176]
        ldp     x8, x9, [x0, #192]
        ldr     x0, [x0, #208]
        ldr     q4, [x3, #64]
        lsl     x10, x2, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        bit     v16.16b, v0.16b, v25.16b
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x9, #1
        lsl     x17, x0, #1
        mul     x19, x1, x1
        ldr     q5, [x3, #80]
        umulh   x20, x1, x1
        mul     x21, x10, x17
        umulh   x22, x10, x17
        adds    x19, x19, x21
        bit     v17.16b, v1.16b, v25.16b
        adc     x20, x20, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x19, x19, x21
        adc     x20, x20, x22
        ldr     q6, [x3, #96]
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x19, x19, x21
        adc     x20, x20, x22
        bit     v18.16b, v2.16b, v25.16b
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x19, x19, x21
        adc     x20, x20, x22
        and     x21, x19, #0x3ffffffffffffff
        ldr     q7, [x3, #112]
        lsr     x19, x19, #58
        orr     x19, x19, x20, lsl #6
        mul     x20, x7, x14
        umulh   x7, x7, x14
        mul     x22, x1, x10
        bit     v19.16b, v3.16b, v25.16b
        umulh   x10, x1, x10
        adds    x20, x20, x22
        adc     x7, x7, x10
        mul     x10, x11, x17
        ldr     q0, [x3, #128]
        umulh   x22, x11, x17
        adds    x10, x20, x10
        adc     x7, x7, x22
        mul     x20, x12, x16
        umulh   x22, x12, x16
        bit     v20.16b, v4.16b, v25.16b
        adds    x10, x10, x20
        adc     x7, x7, x22
        mul     x20, x13, x15
        umulh   x22, x13, x15
        bit     v21.16b, v5.16b, v25.16b
        adds    x10, x10, x20
        adc     x7, x7, x22
        adds    x10, x10, x19
        adc     x7, x7, xzr
        and     x19, x10, #0x3ffffffffffffff
        bit     v22.16b, v6.16b, v25.16b
        lsr     x10, x10, #58
        orr     x7, x10, x7, lsl #6
        mul     x10, x2, x2
        umulh   x20, x2, x2
        bit     v23.16b, v7.16b, v25.16b
        mul     x22, x1, x11
        umulh   x23, x1, x11
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x12, x17
        bit     v24.16b, v0.16b, v25.16b
        umulh   x23, x12, x17
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x13, x16
        cmhi    v25.2d, v27.2d, v26.2d
        umulh   x23, x13, x16
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        add     v26.2d, v26.2d, v28.2d
        adds    x10, x10, x22
        adc     x20, x20, x23
        adds    x7, x10, x7
        adc     x10, x20, xzr
        ldr     q1, [x3, #144]
        and     x20, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x10, lsl #6
        mul     x10, x8, x15
        umulh   x8, x8, x15
        ldr     q2, [x3, #160]
        mul     x22, x1, x12
        umulh   x23, x1, x12
        adds    x10, x10, x22
        adc     x8, x8, x23
        ldr     q3, [x3, #176]
        mul     x22, x2, x11
        umulh   x11, x2, x11
        adds    x10, x10, x22
        adc     x8, x8, x11
        mul     x11, x13, x17
        ldr     q4, [x3, #192]
        umulh   x22, x13, x17
        adds    x10, x10, x11
        adc     x8, x8, x22
        mul     x11, x14, x16
        ldr     q5, [x3, #208]
        umulh   x22, x14, x16
        adds    x10, x10, x11
        adc     x8, x8, x22
        adds    x7, x10, x7
        adc     x8, x8, xzr
        bit     v16.16b, v1.16b, v25.16b
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x20, x10, [sp, #336]
        ldr     q6, [x3, #224]
        mul     x8, x4, x4
        umulh   x10, x4, x4
        mul     x11, x1, x13
        umulh   x20, x1, x13
        adds    x8, x8, x11
        bit     v17.16b, v2.16b, v25.16b
        adc     x10, x10, x20
        mul     x11, x2, x12
        umulh   x20, x2, x12
        adds    x8, x8, x11
        ldr     q7, [x3, #240]
        adc     x10, x10, x20
        mul     x11, x14, x17
        umulh   x20, x14, x17
        adds    x8, x8, x11
        adc     x10, x10, x20
        bit     v18.16b, v3.16b, v25.16b
        mul     x11, x15, x16
        umulh   x20, x15, x16
        adds    x8, x8, x11
        adc     x10, x10, x20
        ldr     q0, [x3, #256]
        adds    x7, x8, x7
        adc     x8, x10, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        bit     v19.16b, v4.16b, v25.16b
        mul     x8, x9, x16
        umulh   x9, x9, x16
        mul     x11, x1, x14
        umulh   x20, x1, x14
        ldr     q1, [x3, #272]
        adds    x8, x8, x11
        adc     x9, x9, x20
        mul     x11, x2, x13
        umulh   x20, x2, x13
        adds    x8, x8, x11
        bit     v20.16b, v5.16b, v25.16b
        adc     x9, x9, x20
        mul     x11, x4, x12
        umulh   x12, x4, x12
        adds    x8, x8, x11
        bit     v21.16b, v6.16b, v25.16b
        adc     x9, x9, x12
        mul     x11, x15, x17
        umulh   x12, x15, x17
        adds    x8, x8, x11
        adc     x9, x9, x12
        bit     v22.16b, v7.16b, v25.16b
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        bit     v23.16b, v0.16b, v25.16b
        stp     x10, x9, [sp, #352]
        mul     x8, x5, x5
        umulh   x9, x5, x5
        mul     x10, x1, x15
        bit     v24.16b, v1.16b, v25.16b
        umulh   x11, x1, x15
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x2, x14
        umulh   x11, x2, x14
        cmhi    v25.2d, v27.2d, v26.2d
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x4, x13
        umulh   x11, x4, x13
        add     v26.2d, v26.2d, v28.2d
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x16, x17
        umulh   x11, x16, x17
        adds    x8, x8, x10
        ldr     q2, [x3, #288]
        adc     x9, x9, x11
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        ldr     q3, [x3, #304]
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x0, x17
        umulh   x0, x0, x17
        mul     x10, x1, x16
        ldr     q4, [x3, #320]
        umulh   x11, x1, x16
        adds    x8, x8, x10
        adc     x0, x0, x11
        mul     x10, x2, x15
        ldr     q5, [x3, #336]
        umulh   x11, x2, x15
        adds    x8, x8, x10
        adc     x0, x0, x11
        mul     x10, x4, x14
        umulh   x11, x4, x14
        ldr     q6, [x3, #352]
        adds    x8, x8, x10
        adc     x0, x0, x11
        mul     x10, x5, x13
        umulh   x11, x5, x13
        bit     v16.16b, v2.16b, v25.16b
        adds    x8, x8, x10
        adc     x0, x0, x11
        adds    x7, x8, x7
        adc     x0, x0, xzr
        and     x8, x7, #0x3ffffffffffffff
        ldr     q7, [x3, #368]
        lsr     x7, x7, #58
        orr     x0, x7, x0, lsl #6
        stp     x9, x8, [sp, #368]
        mul     x7, x6, x6
        bit     v17.16b, v3.16b, v25.16b
        umulh   x6, x6, x6
        mul     x8, x1, x17
        umulh   x1, x1, x17
        adds    x7, x7, x8
        adc     x1, x6, x1
        ldr     q0, [x3, #384]
        mul     x6, x2, x16
        umulh   x2, x2, x16
        adds    x6, x7, x6
        adc     x1, x1, x2
        bit     v18.16b, v4.16b, v25.16b
        mul     x2, x4, x15
        umulh   x4, x4, x15
        adds    x2, x6, x2
        adc     x1, x1, x4
        mul     x4, x5, x14
        ldr     q1, [x3, #400]
        umulh   x5, x5, x14
        adds    x2, x2, x4
        adc     x1, x1, x5
        adds    x0, x2, x0
        bit     v19.16b, v5.16b, v25.16b
        adc     x1, x1, xzr
        and     x2, x0, #0x1ffffffffffffff
        lsr     x0, x0, #57
        orr     x0, x0, x1, lsl #7
        add     x0, x21, x0
        ldr     q2, [x3, #416]
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x19, x0
        stp     x1, x0, [sp, #320]
        bit     v20.16b, v6.16b, v25.16b
        str     x2, [sp, #384]
        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x4, x5, [x0, #160]
        ldp     x6, x7, [x0, #176]
        bit     v21.16b, v7.16b, v25.16b
        ldp     x8, x9, [x0, #192]
        ldr     x0, [x0, #208]
        add     x10, sp, #680
        ldp     x11, x12, [x10]
        bit     v22.16b, v0.16b, v25.16b
        ldp     x13, x14, [x10, #16]
        ldp     x15, x16, [x10, #32]
        ldp     x17, x19, [x10, #48]
        ldr     x10, [x10, #64]
        mul     x20, x2, x12
        bit     v23.16b, v1.16b, v25.16b
        umulh   x21, x2, x12
        stp     x20, x21, [sp, #0]
        mul     x22, x4, x13
        umulh   x23, x4, x13
        bit     v24.16b, v2.16b, v25.16b
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x5, x14
        umulh   x23, x5, x14
        cmhi    v25.2d, v27.2d, v26.2d
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x6, x15
        umulh   x23, x6, x15
        add     v26.2d, v26.2d, v28.2d
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x7, x16
        ldr     q3, [x3, #432]
        umulh   x23, x7, x16
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x8, x17
        ldr     q4, [x3, #448]
        umulh   x23, x8, x17
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        ldr     q5, [x3, #464]
        mul     x22, x9, x19
        umulh   x23, x9, x19
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        ldr     q6, [x3, #480]
        mul     x22, x0, x10
        umulh   x23, x0, x10
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        ldr     q7, [x3, #496]
        adc     x21, x21, x23
        mul     x22, x1, x11
        umulh   x23, x1, x11
        adds    x22, x20, x22
        adc     x23, x21, x23
        bit     v16.16b, v3.16b, v25.16b
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x2, x0
        sub     x23, x10, x12
        ldr     q0, [x3, #512]
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x9
        sub     x25, x19, x13
        mul     x26, x23, x25
        bit     v17.16b, v4.16b, v25.16b
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x8
        ldr     q1, [x3, #528]
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        bit     v18.16b, v5.16b, v25.16b
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        ldr     q2, [x3, #544]
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        bit     v19.16b, v6.16b, v25.16b
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x22, x23, x22, lsl #6
        ldr     q3, [x3, #560]
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x4, x0
        sub     x25, x10, x13
        bit     v20.16b, v7.16b, v25.16b
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x5, x9
        sub     x27, x19, x14
        bit     v21.16b, v0.16b, v25.16b
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x6, x8
        bit     v22.16b, v1.16b, v25.16b
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        bit     v23.16b, v2.16b, v25.16b
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x2
        sub     x27, x12, x11
        bit     v24.16b, v3.16b, v25.16b
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        cmhi    v25.2d, v27.2d, v26.2d
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        add     v26.2d, v26.2d, v28.2d
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldp     x23, x24, [sp, #16]
        ldr     q4, [x3, #576]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x5, x0
        sub     x24, x10, x14
        mul     x25, x23, x24
        ldr     q5, [x3, #592]
        smulh   x23, x23, x24
        sub     x24, x6, x9
        sub     x26, x19, x15
        mul     x27, x24, x26
        ldr     q6, [x3, #608]
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x7, x8
        sub     x26, x17, x16
        ldr     q7, [x3, #624]
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        ldr     q0, [x3, #640]
        adc     x23, x23, x23
        sub     x25, x1, x4
        sub     x26, x13, x11
        mul     x27, x25, x26
        bit     v16.16b, v4.16b, v25.16b
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        ldr     q1, [x3, #656]
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        bit     v17.16b, v5.16b, v25.16b
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x6, x0
        ldr     q2, [x3, #672]
        sub     x25, x10, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x7, x9
        bit     v18.16b, v6.16b, v25.16b
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        ldr     q3, [x3, #688]
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x5
        sub     x27, x14, x11
        bit     v19.16b, v7.16b, v25.16b
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x2, x4
        ldr     q4, [x3, #704]
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        bit     v20.16b, v0.16b, v25.16b
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        bit     v21.16b, v1.16b, v25.16b
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #408]
        bit     v22.16b, v2.16b, v25.16b
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x7, x0
        sub     x24, x10, x16
        bit     v23.16b, v3.16b, v25.16b
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x19, x17
        bit     v24.16b, v4.16b, v25.16b
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        cmhi    v25.2d, v27.2d, v26.2d
        adc     x23, x23, x23
        sub     x25, x1, x6
        sub     x26, x15, x11
        mul     x27, x25, x26
        add     v26.2d, v26.2d, v28.2d
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x2, x5
        sub     x26, x14, x12
        ldr     q5, [x3, #720]
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        ldr     q6, [x3, #736]
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        ldr     q7, [x3, #752]
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        ldr     q0, [x3, #768]
        sbc     x21, x21, x25
        sub     x23, x8, x0
        sub     x25, x10, x17
        mul     x26, x23, x25
        smulh   x23, x23, x25
        ldr     q1, [x3, #784]
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x7
        sub     x27, x16, x11
        bit     v16.16b, v5.16b, v25.16b
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x2, x6
        ldr     q2, [x3, #800]
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        bit     v17.16b, v6.16b, v25.16b
        adc     x23, x23, x26
        sub     x26, x4, x5
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        ldr     q3, [x3, #816]
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        bit     v18.16b, v7.16b, v25.16b
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldr     q4, [x3, #832]
        stp     x24, x25, [sp, #424]
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x9, x0
        bit     v19.16b, v0.16b, v25.16b
        sub     x24, x10, x19
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        ldr     q5, [x3, #848]
        adc     x23, x23, x23
        sub     x25, x1, x8
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        bit     v20.16b, v1.16b, v25.16b
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x2, x7
        sub     x26, x16, x12
        bit     v21.16b, v2.16b, v25.16b
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x6
        bit     v22.16b, v3.16b, v25.16b
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        bit     v23.16b, v4.16b, v25.16b
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        bit     v24.16b, v5.16b, v25.16b
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        cmhi    v25.2d, v27.2d, v26.2d
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x1, x9
        sub     x25, x19, x11
        mul     x26, x23, x25
        add     v26.2d, v26.2d, v28.2d
        smulh   x23, x23, x25
        sub     x25, x2, x8
        sub     x27, x17, x12
        mul     x28, x25, x27
        ldr     q6, [x3, #864]
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x4, x7
        sub     x27, x16, x13
        ldr     q7, [x3, #880]
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        ldr     q0, [x3, #896]
        sub     x6, x5, x6
        sub     x15, x15, x14
        mul     x25, x6, x15
        smulh   x6, x6, x15
        adds    x15, x26, x25
        ldr     q1, [x3, #912]
        adc     x6, x23, x6
        adds    x15, x15, x20
        adc     x6, x6, x21
        adds    x15, x15, x22
        ldr     q2, [x3, #928]
        adc     x6, x6, xzr
        and     x22, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x6, x15, x6, lsl #6
        stp     x24, x22, [sp, #440]
        bit     v16.16b, v6.16b, v25.16b
        ldp     x15, x22, [sp, #112]
        subs    x15, x20, x15
        sbc     x20, x21, x22
        sub     x0, x1, x0
        ldr     q3, [x3, #944]
        sub     x1, x10, x11
        mul     x10, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x9
        sub     x2, x19, x12
        bit     v17.16b, v7.16b, v25.16b
        mul     x9, x1, x2
        smulh   x1, x1, x2
        adds    x2, x10, x9
        adc     x0, x0, x1
        ldr     q4, [x3, #960]
        sub     x1, x4, x8
        sub     x4, x17, x13
        mul     x8, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x8
        bit     v18.16b, v0.16b, v25.16b
        adc     x0, x0, x1
        sub     x1, x5, x7
        sub     x4, x16, x14
        mul     x5, x1, x4
        ldr     q5, [x3, #976]
        smulh   x1, x1, x4
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x15
        adc     x0, x0, x20
        bit     v19.16b, v1.16b, v25.16b
        adds    x1, x1, x6
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldr     q6, [x3, #992]
        ldp     x1, x4, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        bit     v20.16b, v2.16b, v25.16b
        add     x0, x4, x0
        stp     x1, x0, [sp, #392]
        str     x2, [sp, #456]
        ldp     x0, x1, [sp, #320]
        ldp     x2, x4, [sp, #336]
        bit     v21.16b, v3.16b, v25.16b
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        ldr     x9, [sp, #384]
        add     x10, sp, #608
        bit     v22.16b, v4.16b, v25.16b
        ldp     x11, x12, [x10]
        ldp     x13, x14, [x10, #16]
        ldp     x15, x16, [x10, #32]
        ldp     x17, x19, [x10, #48]
        ldr     x10, [x10, #64]
        bit     v23.16b, v5.16b, v25.16b
        mul     x20, x1, x12
        umulh   x21, x1, x12
        stp     x20, x21, [sp, #0]
        mul     x22, x2, x13
        bit     v24.16b, v6.16b, v25.16b
        umulh   x23, x2, x13
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x4, x14
        cmhi    v25.2d, v27.2d, v26.2d
        umulh   x23, x4, x14
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        add     v26.2d, v26.2d, v28.2d
        mul     x22, x5, x15
        umulh   x23, x5, x15
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        ldr     q7, [x3, #1008]
        mul     x22, x6, x16
        umulh   x23, x6, x16
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        ldr     q0, [x3, #1024]
        adc     x21, x21, x23
        mul     x22, x7, x17
        umulh   x23, x7, x17
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        ldr     q1, [x3, #1040]
        adc     x21, x21, x23
        mul     x22, x8, x19
        umulh   x23, x8, x19
        stp     x22, x23, [sp, #96]
        ldr     q2, [x3, #1056]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x10
        umulh   x23, x9, x10
        stp     x22, x23, [sp, #112]
        ldr     q3, [x3, #1072]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x0, x11
        umulh   x23, x0, x11
        bit     v16.16b, v7.16b, v25.16b
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x1, x9
        ldr     q4, [x3, #1088]
        sub     x23, x10, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x2, x8
        bit     v17.16b, v0.16b, v25.16b
        sub     x25, x19, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        ldr     q5, [x3, #1104]
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        bit     v18.16b, v1.16b, v25.16b
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        ldr     q6, [x3, #1120]
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        bit     v19.16b, v2.16b, v25.16b
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        ldr     q7, [x3, #1136]
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        bit     v20.16b, v3.16b, v25.16b
        sub     x23, x2, x9
        sub     x25, x10, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x4, x8
        bit     v21.16b, v4.16b, v25.16b
        sub     x27, x19, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        bit     v22.16b, v5.16b, v25.16b
        adc     x23, x23, x25
        sub     x25, x5, x7
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        bit     v23.16b, v6.16b, v25.16b
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x0, x1
        bit     v24.16b, v7.16b, v25.16b
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        cmhi    v25.2d, v27.2d, v26.2d
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        add     v26.2d, v26.2d, v28.2d
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldr     q0, [x3, #1152]
        ldp     x23, x24, [sp, #16]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x4, x9
        sub     x24, x10, x14
        ldr     q1, [x3, #1168]
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x5, x8
        sub     x26, x19, x15
        ldr     q2, [x3, #1184]
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x6, x7
        ldr     q3, [x3, #1200]
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        ldr     q4, [x3, #1216]
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x0, x2
        sub     x26, x13, x11
        bit     v16.16b, v0.16b, v25.16b
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        ldr     q5, [x3, #1232]
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        bit     v17.16b, v1.16b, v25.16b
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        ldr     q6, [x3, #1248]
        sbc     x21, x21, x25
        sub     x23, x5, x9
        sub     x25, x10, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        bit     v18.16b, v2.16b, v25.16b
        sub     x25, x6, x8
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        ldr     q7, [x3, #1264]
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x0, x4
        bit     v19.16b, v3.16b, v25.16b
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        ldr     q0, [x3, #1280]
        adc     x23, x23, x26
        sub     x26, x1, x2
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        bit     v20.16b, v4.16b, v25.16b
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        bit     v21.16b, v5.16b, v25.16b
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        bit     v22.16b, v6.16b, v25.16b
        add     x23, sp, #464
        stp     x24, x25, [x23, #16]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        bit     v23.16b, v7.16b, v25.16b
        sbc     x21, x21, x24
        sub     x23, x6, x9
        sub     x24, x10, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        bit     v24.16b, v0.16b, v25.16b
        sub     x24, x7, x8
        sub     x26, x19, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        cmhi    v25.2d, v27.2d, v26.2d
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x0, x5
        add     v26.2d, v26.2d, v28.2d
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        ldr     q1, [x3, #1296]
        adc     x23, x23, x25
        sub     x25, x1, x4
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        ldr     q2, [x3, #1312]
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        ldr     q3, [x3, #1328]
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldr     q4, [x3, #1344]
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x7, x9
        sub     x25, x10, x17
        ldr     q5, [x3, #1360]
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        bit     v16.16b, v1.16b, v25.16b
        sub     x26, x0, x6
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        ldr     q6, [x3, #1376]
        adc     x23, x23, x26
        sub     x26, x1, x5
        sub     x27, x15, x12
        mul     x28, x26, x27
        bit     v17.16b, v2.16b, v25.16b
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x2, x4
        sub     x27, x14, x13
        ldr     q7, [x3, #1392]
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        bit     v18.16b, v3.16b, v25.16b
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        ldr     q0, [x3, #1408]
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        add     x23, sp, #464
        stp     x24, x25, [x23, #32]
        bit     v19.16b, v4.16b, v25.16b
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x8, x9
        sub     x24, x10, x19
        ldr     q1, [x3, #1424]
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        bit     v20.16b, v5.16b, v25.16b
        sub     x25, x0, x7
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        bit     v21.16b, v6.16b, v25.16b
        adc     x23, x23, x25
        sub     x25, x1, x6
        sub     x26, x16, x12
        mul     x27, x25, x26
        bit     v22.16b, v7.16b, v25.16b
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x2, x5
        sub     x26, x15, x13
        bit     v23.16b, v0.16b, v25.16b
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        bit     v24.16b, v1.16b, v25.16b
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        cmhi    v25.2d, v27.2d, v26.2d
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        add     v26.2d, v26.2d, v28.2d
        sbc     x21, x21, x25
        sub     x23, x0, x8
        sub     x25, x19, x11
        mul     x26, x23, x25
        smulh   x23, x23, x25
        ldr     q2, [x3, #1440]
        sub     x25, x1, x7
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        ldr     q3, [x3, #1456]
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x2, x6
        sub     x27, x16, x13
        mul     x28, x25, x27
        ldr     q4, [x3, #1472]
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x5, x4, x5
        ldr     q5, [x3, #1488]
        sub     x15, x15, x14
        mul     x25, x5, x15
        smulh   x5, x5, x15
        adds    x15, x26, x25
        adc     x5, x23, x5
        ldr     q6, [x3, #1504]
        adds    x15, x15, x20
        adc     x5, x5, x21
        adds    x15, x15, x22
        adc     x5, x5, xzr
        and     x22, x15, #0x3ffffffffffffff
        bit     v16.16b, v2.16b, v25.16b
        lsr     x15, x15, #58
        orr     x5, x15, x5, lsl #6
        add     x15, sp, #464
        stp     x24, x22, [x15, #48]
        ldr     q7, [x3, #1520]
        ldp     x15, x22, [sp, #112]
        subs    x15, x20, x15
        sbc     x20, x21, x22
        sub     x0, x0, x9
        sub     x9, x10, x11
        bit     v17.16b, v3.16b, v25.16b
        mul     x10, x0, x9
        smulh   x0, x0, x9
        sub     x1, x1, x8
        sub     x8, x19, x12
        ldr     q0, [x3, #1536]
        mul     x9, x1, x8
        smulh   x1, x1, x8
        adds    x8, x10, x9
        adc     x0, x0, x1
        sub     x1, x2, x7
        bit     v18.16b, v4.16b, v25.16b
        sub     x2, x17, x13
        mul     x7, x1, x2
        smulh   x1, x1, x2
        adds    x2, x8, x7
        ldr     q1, [x3, #1552]
        adc     x0, x0, x1
        sub     x1, x4, x6
        sub     x4, x16, x14
        mul     x6, x1, x4
        smulh   x1, x1, x4
        bit     v19.16b, v5.16b, v25.16b
        adds    x2, x2, x6
        adc     x0, x0, x1
        adds    x1, x2, x15
        adc     x0, x0, x20
        ldr     q2, [x3, #1568]
        adds    x1, x1, x5
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        bit     v20.16b, v6.16b, v25.16b
        ldp     x1, x4, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        bit     v21.16b, v7.16b, v25.16b
        add     x0, x4, x0
        add     x4, sp, #464
        stp     x1, x0, [x4]
        str     x2, [x4, #64]
        ldp     x0, x1, [sp, #320]
        bit     v22.16b, v0.16b, v25.16b
        ldp     x2, x4, [sp, #336]
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        ldr     x9, [sp, #384]
        bit     v23.16b, v1.16b, v25.16b
        ldp     x10, x11, [sp, #392]
        ldp     x12, x13, [sp, #408]
        ldp     x14, x15, [sp, #424]
        ldp     x16, x17, [sp, #440]
        ldr     x19, [sp, #456]
        bit     v24.16b, v2.16b, v25.16b
        mul     x20, x1, x11
        umulh   x21, x1, x11
        stp     x20, x21, [sp, #0]
        mul     x22, x2, x12
        cmhi    v25.2d, v27.2d, v26.2d
        umulh   x23, x2, x12
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x4, x13
        add     v26.2d, v26.2d, v28.2d
        umulh   x23, x4, x13
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        ldr     q3, [x3, #1584]
        mul     x22, x5, x14
        umulh   x23, x5, x14
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        ldr     q4, [x3, #1600]
        mul     x22, x6, x15
        umulh   x23, x6, x15
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        ldr     q5, [x3, #1616]
        adc     x21, x21, x23
        mul     x22, x7, x16
        umulh   x23, x7, x16
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        ldr     q6, [x3, #1632]
        adc     x21, x21, x23
        mul     x22, x8, x17
        umulh   x23, x8, x17
        stp     x22, x23, [sp, #96]
        ldr     q7, [x3, #1648]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x19
        umulh   x23, x9, x19
        stp     x22, x23, [sp, #112]
        bit     v16.16b, v3.16b, v25.16b
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x0, x10
        umulh   x23, x0, x10
        ldr     q0, [x3, #1664]
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x1, x9
        bit     v17.16b, v4.16b, v25.16b
        sub     x23, x19, x11
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x2, x8
        ldr     q1, [x3, #1680]
        sub     x25, x17, x12
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        bit     v18.16b, v5.16b, v25.16b
        sub     x23, x4, x7
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        ldr     q2, [x3, #1696]
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x15, x14
        mul     x26, x23, x25
        bit     v19.16b, v6.16b, v25.16b
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        ldr     q3, [x3, #1712]
        adds    x23, x23, x20
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        bit     v20.16b, v7.16b, v25.16b
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x2, x9
        bit     v21.16b, v0.16b, v25.16b
        sub     x25, x19, x12
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x4, x8
        bit     v22.16b, v1.16b, v25.16b
        sub     x27, x17, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        bit     v23.16b, v2.16b, v25.16b
        sub     x25, x5, x7
        sub     x27, x16, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        bit     v24.16b, v3.16b, v25.16b
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x0, x1
        cmhi    v25.2d, v27.2d, v26.2d
        sub     x27, x11, x10
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        add     v26.2d, v26.2d, v28.2d
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        ldr     q4, [x3, #1728]
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldr     q5, [x3, #1744]
        ldp     x23, x24, [sp, #16]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x4, x9
        sub     x24, x19, x13
        ldr     q6, [x3, #1760]
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x5, x8
        sub     x26, x17, x14
        ldr     q7, [x3, #1776]
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x6, x7
        ldr     q0, [x3, #1792]
        sub     x26, x16, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        bit     v16.16b, v4.16b, v25.16b
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x0, x2
        sub     x26, x12, x10
        ldr     q1, [x3, #1808]
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        bit     v17.16b, v5.16b, v25.16b
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        ldr     q2, [x3, #1824]
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        bit     v18.16b, v6.16b, v25.16b
        sbc     x21, x21, x25
        sub     x23, x5, x9
        sub     x25, x19, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        ldr     q3, [x3, #1840]
        sub     x25, x6, x8
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        bit     v19.16b, v7.16b, v25.16b
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x0, x4
        ldr     q4, [x3, #1856]
        sub     x27, x13, x10
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        bit     v20.16b, v0.16b, v25.16b
        adc     x23, x23, x26
        sub     x26, x1, x2
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        bit     v21.16b, v1.16b, v25.16b
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        bit     v22.16b, v2.16b, v25.16b
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        bit     v23.16b, v3.16b, v25.16b
        stp     x24, x25, [sp, #408]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x6, x9
        bit     v24.16b, v4.16b, v25.16b
        sub     x24, x19, x15
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x7, x8
        cmhi    v25.2d, v27.2d, v26.2d
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        add     v26.2d, v26.2d, v28.2d
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x0, x5
        sub     x26, x14, x10
        ldr     q5, [x3, #1872]
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x1, x4
        ldr     q6, [x3, #1888]
        sub     x26, x13, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        ldr     q7, [x3, #1904]
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        ldr     q0, [x3, #1920]
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        ldr     q1, [x3, #1936]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x7, x9
        sub     x25, x19, x16
        mul     x26, x23, x25
        bit     v16.16b, v5.16b, v25.16b
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x0, x6
        ldr     q2, [x3, #1952]
        sub     x27, x15, x10
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        bit     v17.16b, v6.16b, v25.16b
        sub     x26, x1, x5
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        ldr     q3, [x3, #1968]
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x2, x4
        sub     x27, x13, x12
        mul     x28, x26, x27
        bit     v18.16b, v7.16b, v25.16b
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        ldr     q4, [x3, #1984]
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        bit     v19.16b, v0.16b, v25.16b
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #424]
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        ldr     q5, [x3, #2000]
        sbc     x21, x21, x24
        sub     x23, x8, x9
        sub     x24, x19, x17
        mul     x25, x23, x24
        smulh   x23, x23, x24
        bit     v20.16b, v1.16b, v25.16b
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x0, x7
        sub     x26, x16, x10
        bit     v21.16b, v2.16b, v25.16b
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x1, x6
        bit     v22.16b, v3.16b, v25.16b
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        bit     v23.16b, v4.16b, v25.16b
        adc     x23, x23, x25
        sub     x25, x2, x5
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        bit     v24.16b, v5.16b, v25.16b
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        cmhi    v25.2d, v27.2d, v26.2d
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        add     v26.2d, v26.2d, v28.2d
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x0, x8
        sub     x25, x17, x10
        ldr     q6, [x3, #2016]
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x1, x7
        sub     x27, x16, x11
        ldr     q7, [x3, #2032]
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x2, x6
        ldr     q0, [x3, #2048]
        sub     x27, x15, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        ldr     q1, [x3, #2064]
        adc     x23, x23, x25
        sub     x5, x4, x5
        sub     x14, x14, x13
        mul     x25, x5, x14
        smulh   x5, x5, x14
        ldr     q2, [x3, #2080]
        adds    x14, x26, x25
        adc     x5, x23, x5
        adds    x14, x14, x20
        adc     x5, x5, x21
        bit     v16.16b, v6.16b, v25.16b
        adds    x14, x14, x22
        adc     x5, x5, xzr
        and     x22, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x5, x14, x5, lsl #6
        ldr     q3, [x3, #2096]
        stp     x24, x22, [sp, #440]
        ldp     x14, x22, [sp, #112]
        subs    x14, x20, x14
        sbc     x20, x21, x22
        bit     v17.16b, v7.16b, v25.16b
        sub     x0, x0, x9
        sub     x9, x19, x10
        mul     x10, x0, x9
        smulh   x0, x0, x9
        sub     x1, x1, x8
        ldr     q4, [x3, #2112]
        sub     x8, x17, x11
        mul     x9, x1, x8
        smulh   x1, x1, x8
        adds    x8, x10, x9
        bit     v18.16b, v0.16b, v25.16b
        adc     x0, x0, x1
        sub     x1, x2, x7
        sub     x2, x16, x12
        mul     x7, x1, x2
        smulh   x1, x1, x2
        ldr     q5, [x3, #2128]
        adds    x2, x8, x7
        adc     x0, x0, x1
        sub     x1, x4, x6
        sub     x4, x15, x13
        bit     v19.16b, v1.16b, v25.16b
        mul     x6, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x6
        adc     x0, x0, x1
        adds    x1, x2, x14
        ldr     q6, [x3, #2144]
        adc     x0, x0, x20
        adds    x1, x1, x5
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        bit     v20.16b, v2.16b, v25.16b
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x4, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        bit     v21.16b, v3.16b, v25.16b
        lsr     x0, x0, #58
        add     x0, x4, x0
        stp     x1, x0, [sp, #392]
        str     x2, [sp, #456]
        bit     v22.16b, v4.16b, v25.16b
        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #464
        ldr     x4, [sp, #152]
        ldp     x5, x6, [x2]
        bit     v23.16b, v5.16b, v25.16b
        ldp     x7, x8, [x4]
        add     x5, x5, x0
        sub     x5, x5, x7
        add     x6, x6, x0
        bit     v24.16b, v6.16b, v25.16b
        sub     x6, x6, x8
        ldp     x7, x8, [x2, #16]
        ldp     x9, x10, [x4, #16]
        add     x7, x7, x0
        sub     x7, x7, x9
        cmhi    v25.2d, v27.2d, v26.2d
        add     x8, x8, x0
        sub     x8, x8, x10
        ldp     x9, x10, [x2, #32]
        ldp     x11, x12, [x4, #32]
        ldr     q7, [x3, #2160]
        add     x9, x9, x0
        sub     x9, x9, x11
        add     x10, x10, x0
        sub     x10, x10, x12
        ldp     x11, x12, [x2, #48]
        ldr     q0, [x3, #2176]
        ldp     x13, x14, [x4, #48]
        add     x11, x11, x0
        sub     x11, x11, x13
        add     x0, x12, x0
        ldr     q1, [x3, #2192]
        sub     x0, x0, x14
        ldr     x2, [x2, #64]
        ldr     x4, [x4, #64]
        add     x1, x2, x1
        sub     x1, x1, x4
        ldr     q2, [x3, #2208]
        and     x2, x5, #0x3ffffffffffffff
        lsr     x4, x5, #58
        add     x4, x6, x4
        and     x5, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        ldr     q3, [x3, #2224]
        add     x4, x7, x4
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x4, x8, x4
        bit     v16.16b, v7.16b, v25.16b
        and     x7, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x8, sp, #896
        stp     x6, x7, [x8, #16]
        add     x4, x9, x4
        ldr     q4, [x3, #2240]
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x4, x10, x4
        and     x7, x4, #0x3ffffffffffffff
        bit     v17.16b, v0.16b, v25.16b
        lsr     x4, x4, #58
        add     x8, sp, #896
        stp     x6, x7, [x8, #32]
        add     x4, x11, x4
        and     x6, x4, #0x3ffffffffffffff
        ldr     q5, [x3, #2256]
        lsr     x4, x4, #58
        add     x0, x0, x4
        and     x4, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        bit     v18.16b, v1.16b, v25.16b
        add     x7, sp, #896
        stp     x6, x4, [x7, #48]
        add     x0, x1, x0
        and     x1, x0, #0x1ffffffffffffff
        lsr     x0, x0, #57
        ldr     q6, [x3, #2272]
        add     x0, x2, x0
        and     x2, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x5, x0
        bit     v19.16b, v2.16b, v25.16b
        add     x4, sp, #896
        stp     x2, x0, [x4]
        str     x1, [x4, #64]
        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        ldr     q7, [x3, #2288]
        ldr     x2, [sp, #152]
        ldp     x4, x5, [sp, #392]
        ldp     x6, x7, [x2, #72]
        add     x4, x4, x0
        bit     v20.16b, v3.16b, v25.16b
        sub     x4, x4, x6
        add     x5, x5, x0
        sub     x5, x5, x7
        ldp     x6, x7, [sp, #408]
        ldp     x8, x9, [x2, #88]
        bit     v21.16b, v4.16b, v25.16b
        add     x6, x6, x0
        sub     x6, x6, x8
        add     x7, x7, x0
        sub     x7, x7, x9
        bit     v22.16b, v5.16b, v25.16b
        ldp     x8, x9, [sp, #424]
        ldp     x10, x11, [x2, #104]
        add     x8, x8, x0
        sub     x8, x8, x10
        add     x9, x9, x0
        bit     v23.16b, v6.16b, v25.16b
        sub     x9, x9, x11
        ldp     x10, x11, [sp, #440]
        ldp     x12, x13, [x2, #120]
        add     x10, x10, x0
        bit     v24.16b, v7.16b, v25.16b
        sub     x10, x10, x12
        add     x0, x11, x0
        sub     x0, x0, x13
        ldr     x11, [sp, #456]
        ldr     x2, [x2, #136]
        str     q16, [x3, #7136]
        add     x1, x11, x1
        sub     x1, x1, x2
        and     x2, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        str     q17, [x3, #7152]
        add     x4, x5, x4
        and     x5, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x4, x6, x4
        and     x6, x4, #0x3ffffffffffffff
        str     q18, [x3, #7168]
        lsr     x4, x4, #58
        add     x4, x7, x4
        and     x7, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        str     q19, [x3, #7184]
        add     x11, sp, #976
        stp     x6, x7, [x11, #16]
        add     x4, x8, x4
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        str     q20, [x3, #7200]
        add     x4, x9, x4
        and     x7, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x8, sp, #976
        str     q21, [x3, #7216]
        stp     x6, x7, [x8, #32]
        add     x4, x10, x4
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x0, x0, x4
        str     q22, [x3, #7232]
        and     x4, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x7, sp, #976
        stp     x6, x4, [x7, #48]
        str     q23, [x3, #7248]
        add     x0, x1, x0
        and     x1, x0, #0x1ffffffffffffff
        lsr     x0, x0, #57
        add     x0, x2, x0
        and     x2, x0, #0x3ffffffffffffff
        str     q24, [x3, #7264]
        lsr     x0, x0, #58
        add     x0, x5, x0
        add     x4, sp, #976
        stp     x2, x0, [x4]
        str     x1, [x4, #64]
        movi    v0.2d, #0xffffffff
        add     x0, sp, #896
        ldp     x1, x2, [x0]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #32]
        ushr    v0.2d, v0.2d, #3
        movi    v1.2d, #0xffffffff
        ldp     x8, x9, [x0, #48]
        ldr     x0, [x0, #64]
        ldr     x10, [sp, #152]
        ushr    v1.2d, v1.2d, #4
        ldp     q2, q3, [sp, #896]
        ldp     q4, q5, [sp, #928]
        ldr     d6, [sp, #960]
        ldp     q7, q8, [sp, #976]
        add     x11, sp, #1008
        ldp     q9, q10, [x11, #0]
        ldr     d11, [sp, #1040]
        ldp     x11, x12, [x10, #144]
        ldp     x13, x14, [x10, #160]
        ldp     x15, x16, [x10, #176]
        ldp     x17, x19, [x10, #192]
        ldr     x10, [x10, #208]
        trn1    v12.2d, v2.2d, v7.2d
        trn2    v2.2d, v2.2d, v7.2d
        trn1    v7.2d, v3.2d, v8.2d
        trn2    v3.2d, v3.2d, v8.2d
        mul     x20, x2, x12
        umulh   x21, x2, x12
        trn1    v8.2d, v4.2d, v9.2d
        trn2    v4.2d, v4.2d, v9.2d
        trn1    v9.2d, v5.2d, v10.2d
        trn2    v5.2d, v5.2d, v10.2d
        trn1    v6.2d, v6.2d, v11.2d
        and     v10.16b, v12.16b, v0.16b
        ushr    v11.2d, v12.2d, #29
        stp     x20, x21, [sp, #0]
        mul     x22, x4, x13
        umulh   x23, x4, x13
        uzp1    v10.4s, v10.4s, v11.4s
        and     v11.16b, v2.16b, v0.16b
        ushr    v2.2d, v2.2d, #29
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x5, x14
        umulh   x23, x5, x14
        uzp1    v2.4s, v11.4s, v2.4s
        and     v11.16b, v7.16b, v0.16b
        ushr    v7.2d, v7.2d, #29
        uzp1    v7.4s, v11.4s, v7.4s
        and     v11.16b, v3.16b, v0.16b
        ushr    v3.2d, v3.2d, #29
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x6, x15
        umulh   x23, x6, x15
        uzp1    v3.4s, v11.4s, v3.4s
        and     v11.16b, v8.16b, v0.16b
        ushr    v8.2d, v8.2d, #29
        uzp1    v8.4s, v11.4s, v8.4s
        and     v11.16b, v4.16b, v0.16b
        ushr    v4.2d, v4.2d, #29
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x7, x16
        umulh   x23, x7, x16
        uzp1    v4.4s, v11.4s, v4.4s
        and     v11.16b, v9.16b, v0.16b
        ushr    v9.2d, v9.2d, #29
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x8, x17
        umulh   x23, x8, x17
        uzp1    v9.4s, v11.4s, v9.4s
        and     v11.16b, v5.16b, v0.16b
        ushr    v5.2d, v5.2d, #29
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x19
        umulh   x23, x9, x19
        uzp1    v5.4s, v11.4s, v5.4s
        and     v11.16b, v6.16b, v0.16b
        ushr    v6.2d, v6.2d, #29
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x0, x10
        umulh   x23, x0, x10
        uzp1    v6.4s, v11.4s, v6.4s
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x1, x11
        umulh   x23, x1, x11
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        ext     v11.16b, v6.16b, v10.16b, #8
        ext     v12.16b, v10.16b, v2.16b, #8
        ext     v13.16b, v2.16b, v7.16b, #8
        ext     v14.16b, v7.16b, v3.16b, #8
        ext     v15.16b, v3.16b, v8.16b, #8
        ext     v16.16b, v8.16b, v4.16b, #8
        ext     v17.16b, v4.16b, v9.16b, #8
        ext     v18.16b, v9.16b, v5.16b, #8
        ext     v19.16b, v5.16b, v6.16b, #8
        umull   v20.2d, v10.2s, v10.2s
        umull2  v21.2d, v10.4s, v10.4s
        shl     v22.4s, v10.4s, #1
        adc     x21, x23, x21
        sub     x22, x2, x0
        sub     x23, x10, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x9
        sub     x25, x19, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        umull   v23.2d, v22.2s, v12.2s
        adds    x24, x24, x26
        umlal   v21.2d, v22.2s, v2.2s
        umull   v24.2d, v22.2s, v13.2s
        umull   v25.2d, v22.2s, v7.2s
        adc     x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        umull   v26.2d, v22.2s, v14.2s
        umull   v27.2d, v22.2s, v3.2s
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        umull   v28.2d, v22.2s, v15.2s
        umull   v29.2d, v22.2s, v8.2s
        adds    x24, x24, x26
        umlal2  v24.2d, v22.4s, v12.4s
        adc     x22, x22, x23
        adds    x23, x24, x24
        umlal2  v25.2d, v22.4s, v2.4s
        adc     x22, x22, x22
        adds    x23, x23, x20
        umlal2  v26.2d, v22.4s, v13.4s
        umlal2  v27.2d, v22.4s, v7.4s
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        umlal2  v28.2d, v22.4s, v14.4s
        umlal2  v29.2d, v22.4s, v3.4s
        shl     v12.4s, v10.4s, #2
        umlal2  v20.2d, v12.4s, v6.4s
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        umlal   v25.2d, v2.2s, v2.2s
        umlal2  v27.2d, v2.4s, v2.4s
        shl     v12.4s, v2.4s, #1
        sbc     x21, x21, x25
        sub     x23, x4, x0
        sub     x25, x10, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x5, x9
        sub     x27, x19, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        umlal   v26.2d, v12.2s, v13.2s
        umlal   v27.2d, v12.2s, v7.2s
        adc     x23, x23, x25
        sub     x25, x6, x8
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        umlal   v28.2d, v12.2s, v14.2s
        umlal   v29.2d, v12.2s, v3.2s
        adds    x26, x26, x28
        umlal2  v28.2d, v12.4s, v13.4s
        umlal2  v29.2d, v12.4s, v7.4s
        shl     v12.4s, v2.4s, #2
        adc     x23, x23, x25
        adds    x25, x26, x26
        umlal   v20.2d, v12.2s, v6.2s
        umlal   v23.2d, v12.2s, v11.2s
        adc     x23, x23, x23
        sub     x26, x1, x2
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        umlal2  v20.2d, v12.4s, v5.4s
        umlal2  v23.2d, v12.4s, v19.4s
        adc     x23, x23, x26
        adds    x25, x25, x20
        umlal2  v21.2d, v12.4s, v6.4s
        umlal   v29.2d, v7.2s, v7.2s
        shl     v12.4s, v7.4s, #2
        adc     x23, x23, x21
        adds    x22, x25, x22
        umlal   v20.2d, v12.2s, v5.2s
        umlal   v23.2d, v12.2s, v19.2s
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        umlal   v21.2d, v12.2s, v6.2s
        umlal   v24.2d, v12.2s, v11.2s
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldp     x23, x24, [sp, #16]
        umlal2  v20.2d, v12.4s, v9.4s
        umlal2  v23.2d, v12.4s, v18.4s
        subs    x20, x20, x23
        umlal2  v21.2d, v12.4s, v5.4s
        umlal2  v24.2d, v12.4s, v19.4s
        sbc     x21, x21, x24
        sub     x23, x5, x0
        sub     x24, x10, x14
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x6, x9
        sub     x26, x19, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        umlal2  v25.2d, v12.4s, v6.4s
        shl     v12.4s, v3.4s, #2
        umlal   v20.2d, v12.2s, v9.2s
        adc     x23, x23, x24
        sub     x24, x7, x8
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        umlal   v23.2d, v12.2s, v18.2s
        umlal   v21.2d, v12.2s, v5.2s
        adc     x23, x23, x24
        adds    x24, x25, x25
        umlal   v24.2d, v12.2s, v19.2s
        umlal   v25.2d, v12.2s, v6.2s
        adc     x23, x23, x23
        sub     x25, x1, x4
        sub     x26, x13, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        umlal   v26.2d, v12.2s, v11.2s
        umlal2  v20.2d, v12.4s, v4.4s
        adc     x23, x23, x25
        adds    x24, x24, x20
        umlal2  v23.2d, v12.4s, v17.4s
        umlal2  v21.2d, v12.4s, v9.4s
        adc     x23, x23, x21
        adds    x22, x24, x22
        umlal2  v24.2d, v12.4s, v18.4s
        umlal2  v25.2d, v12.4s, v5.4s
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        umlal2  v26.2d, v12.4s, v19.4s
        umlal2  v27.2d, v12.4s, v6.4s
        shl     v12.4s, v8.4s, #1
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        umlal2  v20.2d, v12.4s, v8.4s
        shl     v12.4s, v8.4s, #2
        subs    x20, x20, x23
        umlal   v20.2d, v12.2s, v4.2s
        umlal   v23.2d, v12.2s, v17.2s
        umlal   v21.2d, v12.2s, v9.2s
        sbc     x21, x21, x25
        sub     x23, x6, x0
        sub     x25, x10, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x7, x9
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        umlal   v24.2d, v12.2s, v18.2s
        umlal   v25.2d, v12.2s, v5.2s
        adds    x26, x26, x28
        umlal   v26.2d, v12.2s, v19.2s
        umlal   v27.2d, v12.2s, v6.2s
        adc     x23, x23, x25
        adds    x25, x26, x26
        umlal   v28.2d, v12.2s, v11.2s
        umlal2  v23.2d, v12.4s, v16.4s
        adc     x23, x23, x23
        sub     x26, x1, x5
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        umlal2  v21.2d, v12.4s, v4.4s
        umlal2  v24.2d, v12.4s, v17.4s
        adc     x23, x23, x26
        sub     x26, x2, x4
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        umlal2  v25.2d, v12.4s, v9.4s
        umlal2  v26.2d, v12.4s, v18.4s
        adc     x23, x23, x26
        adds    x25, x25, x20
        umlal2  v27.2d, v12.4s, v5.4s
        umlal2  v28.2d, v12.4s, v19.4s
        adc     x23, x23, x21
        adds    x22, x25, x22
        umlal2  v29.2d, v12.4s, v6.4s
        shl     v12.4s, v4.4s, #1
        umlal   v21.2d, v12.2s, v4.2s
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        umlal2  v25.2d, v12.4s, v4.4s
        shl     v12.4s, v4.4s, #2
        umlal   v24.2d, v12.2s, v17.2s
        orr     x22, x22, x23, lsl #6
        add     x23, sp, #536
        stp     x24, x25, [x23, #16]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        umlal   v25.2d, v12.2s, v9.2s
        umlal   v26.2d, v12.2s, v18.2s
        sbc     x21, x21, x24
        sub     x23, x7, x0
        sub     x24, x10, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x19, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        umlal   v27.2d, v12.2s, v5.2s
        umlal   v28.2d, v12.2s, v19.2s
        adc     x23, x23, x24
        adds    x24, x25, x25
        umlal   v29.2d, v12.2s, v6.2s
        umlal2  v26.2d, v12.4s, v17.4s
        adc     x23, x23, x23
        sub     x25, x1, x6
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        umlal2  v27.2d, v12.4s, v9.4s
        umlal2  v28.2d, v12.4s, v18.4s
        adc     x23, x23, x25
        sub     x25, x2, x5
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        umlal2  v29.2d, v12.4s, v5.4s
        shl     v12.4s, v9.4s, #1
        umlal   v27.2d, v12.2s, v9.2s
        adc     x23, x23, x25
        adds    x24, x24, x20
        umlal2  v29.2d, v12.4s, v9.4s
        shl     v12.4s, v9.4s, #2
        umlal   v28.2d, v12.2s, v18.2s
        adc     x23, x23, x21
        adds    x22, x24, x22
        umlal   v29.2d, v12.2s, v5.2s
        stp     q20, q23, [sp, #752]
        stp     q21, q24, [sp, #784]
        stp     q25, q26, [sp, #816]
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        stp     q27, q28, [sp, #848]
        sbc     x21, x21, x25
        sub     x23, x8, x0
        sub     x25, x10, x17
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x7
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        str     q29, [sp, #880]
        shl     v10.4s, v10.4s, #1
        umull   v12.2d, v10.2s, v16.2s
        umull   v13.2d, v10.2s, v4.2s
        umull   v20.2d, v10.2s, v17.2s
        umull   v21.2d, v10.2s, v9.2s
        adds    x25, x25, x28
        umull   v22.2d, v10.2s, v18.2s
        umull   v23.2d, v10.2s, v5.2s
        adc     x23, x23, x26
        sub     x26, x2, x6
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        umull   v24.2d, v10.2s, v19.2s
        umull   v25.2d, v10.2s, v6.2s
        adc     x23, x23, x26
        sub     x26, x4, x5
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        umull   v26.2d, v10.2s, v11.2s
        umlal2  v12.2d, v10.4s, v15.4s
        adds    x25, x25, x28
        umlal2  v13.2d, v10.4s, v8.4s
        umlal2  v20.2d, v10.4s, v16.4s
        adc     x23, x23, x26
        adds    x25, x25, x20
        umlal2  v21.2d, v10.4s, v4.4s
        umlal2  v22.2d, v10.4s, v17.4s
        adc     x23, x23, x21
        adds    x22, x25, x22
        umlal2  v23.2d, v10.4s, v9.4s
        umlal2  v24.2d, v10.4s, v18.4s
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        umlal2  v25.2d, v10.4s, v5.4s
        umlal2  v26.2d, v10.4s, v19.4s
        shl     v2.4s, v2.4s, #1
        orr     x22, x22, x23, lsl #6
        add     x23, sp, #536
        stp     x24, x25, [x23, #32]
        ldp     x23, x24, [sp, #80]
        umlal   v12.2d, v2.2s, v15.2s
        umlal   v13.2d, v2.2s, v8.2s
        subs    x20, x20, x23
        umlal   v20.2d, v2.2s, v16.2s
        umlal   v21.2d, v2.2s, v4.2s
        sbc     x21, x21, x24
        sub     x23, x9, x0
        sub     x24, x10, x19
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x1, x8
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        umlal   v22.2d, v2.2s, v17.2s
        umlal   v23.2d, v2.2s, v9.2s
        adds    x24, x24, x27
        umlal   v24.2d, v2.2s, v18.2s
        umlal   v25.2d, v2.2s, v5.2s
        adc     x23, x23, x25
        sub     x25, x2, x7
        sub     x26, x16, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        umlal   v26.2d, v2.2s, v19.2s
        umlal2  v12.2d, v2.4s, v14.4s
        adc     x23, x23, x25
        sub     x25, x4, x6
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        umlal2  v13.2d, v2.4s, v3.4s
        umlal2  v20.2d, v2.4s, v15.4s
        adc     x23, x23, x25
        adds    x24, x24, x20
        umlal2  v21.2d, v2.4s, v8.4s
        umlal2  v22.2d, v2.4s, v16.4s
        adc     x23, x23, x21
        adds    x22, x24, x22
        umlal2  v23.2d, v2.4s, v4.4s
        umlal2  v24.2d, v2.4s, v17.4s
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        umlal2  v25.2d, v2.4s, v9.4s
        umlal2  v26.2d, v2.4s, v18.4s
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        umlal2  v13.2d, v7.4s, v7.4s
        shl     v2.4s, v7.4s, #1
        umlal   v12.2d, v2.2s, v14.2s
        sbc     x21, x21, x25
        sub     x23, x1, x9
        sub     x25, x19, x11
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x2, x8
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        umlal   v13.2d, v2.2s, v3.2s
        umlal   v20.2d, v2.2s, v15.2s
        adds    x26, x26, x28
        umlal   v21.2d, v2.2s, v8.2s
        umlal   v22.2d, v2.2s, v16.2s
        adc     x23, x23, x25
        sub     x25, x4, x7
        sub     x27, x16, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        umlal   v23.2d, v2.2s, v4.2s
        umlal   v24.2d, v2.2s, v17.2s
        adc     x23, x23, x25
        sub     x6, x5, x6
        sub     x15, x15, x14
        mul     x25, x6, x15
        smulh   x6, x6, x15
        adds    x15, x26, x25
        umlal   v25.2d, v2.2s, v9.2s
        umlal   v26.2d, v2.2s, v18.2s
        adc     x6, x23, x6
        adds    x15, x15, x20
        umlal2  v20.2d, v2.4s, v14.4s
        umlal2  v21.2d, v2.4s, v3.4s
        adc     x6, x6, x21
        adds    x15, x15, x22
        umlal2  v22.2d, v2.4s, v15.4s
        umlal2  v23.2d, v2.4s, v8.4s
        adc     x6, x6, xzr
        and     x22, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        umlal2  v24.2d, v2.4s, v16.4s
        umlal2  v25.2d, v2.4s, v4.4s
        orr     x6, x15, x6, lsl #6
        add     x15, sp, #536
        stp     x24, x22, [x15, #48]
        ldp     x15, x22, [sp, #112]
        umlal2  v26.2d, v2.4s, v17.4s
        umlal   v21.2d, v3.2s, v3.2s
        subs    x15, x20, x15
        umlal2  v23.2d, v3.4s, v3.4s
        shl     v2.4s, v3.4s, #1
        umlal   v22.2d, v2.2s, v15.2s
        sbc     x20, x21, x22
        sub     x0, x1, x0
        sub     x1, x10, x11
        mul     x10, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x9
        sub     x2, x19, x12
        mul     x9, x1, x2
        smulh   x1, x1, x2
        umlal   v23.2d, v2.2s, v8.2s
        umlal   v24.2d, v2.2s, v16.2s
        adds    x2, x10, x9
        umlal   v25.2d, v2.2s, v4.2s
        umlal   v26.2d, v2.2s, v17.2s
        adc     x0, x0, x1
        sub     x1, x4, x8
        sub     x4, x17, x13
        mul     x8, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x8
        umlal2  v24.2d, v2.4s, v15.4s
        umlal2  v25.2d, v2.4s, v8.4s
        adc     x0, x0, x1
        sub     x1, x5, x7
        sub     x4, x16, x14
        mul     x5, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x5
        umlal2  v26.2d, v2.4s, v16.4s
        umlal   v25.2d, v8.2s, v8.2s
        shl     v2.4s, v8.4s, #1
        adc     x0, x0, x1
        adds    x1, x2, x15
        umlal   v26.2d, v2.2s, v16.2s
        shl     v2.4s, v4.4s, #2
        umlal   v12.2d, v2.2s, v11.2s
        adc     x0, x0, x20
        adds    x1, x1, x6
        umlal2  v12.2d, v2.4s, v19.4s
        umlal2  v13.2d, v2.4s, v6.4s
        shl     v2.4s, v9.4s, #2
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        umlal   v12.2d, v2.2s, v19.2s
        umlal   v13.2d, v2.2s, v6.2s
        orr     x0, x1, x0, lsl #7
        ldp     x1, x4, [sp, #128]
        umlal   v20.2d, v2.2s, v11.2s
        umlal2  v12.2d, v2.4s, v18.4s
        add     x0, x1, x0
        umlal2  v13.2d, v2.4s, v5.4s
        umlal2  v20.2d, v2.4s, v19.4s
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        umlal2  v21.2d, v2.4s, v6.4s
        shl     v2.4s, v5.4s, #1
        umlal   v13.2d, v2.2s, v5.2s
        add     x0, x4, x0
        add     x4, sp, #536
        umlal2  v21.2d, v2.4s, v5.4s
        shl     v2.4s, v5.4s, #2
        umlal   v20.2d, v2.2s, v19.2s
        stp     x1, x0, [x4]
        str     x2, [x4, #64]
        add     x0, sp, #1056
        umlal   v21.2d, v2.2s, v6.2s
        umlal   v22.2d, v2.2s, v11.2s
        umlal2  v22.2d, v2.4s, v19.4s
        umlal2  v23.2d, v2.4s, v6.4s
        shl     v2.4s, v6.4s, #1
        umlal   v23.2d, v2.2s, v6.2s
        umlal2  v25.2d, v2.4s, v6.4s
        shl     v2.4s, v6.4s, #2
        umlal   v24.2d, v2.2s, v11.2s
        ldp     q2, q3, [sp, #752]
        ldp     q4, q5, [sp, #784]
        ldp     q6, q7, [sp, #816]
        ldp     q8, q9, [sp, #848]
        ldr     q10, [sp, #880]
        and     v11.16b, v2.16b, v0.16b
        and     v14.16b, v3.16b, v0.16b
        usra    v14.2d, v2.2d, #29
        and     v2.16b, v4.16b, v0.16b
        usra    v2.2d, v3.2d, #29
        and     v3.16b, v5.16b, v0.16b
        usra    v3.2d, v4.2d, #29
        and     v4.16b, v6.16b, v0.16b
        usra    v4.2d, v5.2d, #29
        and     v5.16b, v7.16b, v0.16b
        usra    v5.2d, v6.2d, #29
        and     v6.16b, v8.16b, v0.16b
        usra    v6.2d, v7.2d, #29
        and     v7.16b, v9.16b, v0.16b
        usra    v7.2d, v8.2d, #29
        and     v8.16b, v10.16b, v0.16b
        usra    v8.2d, v9.2d, #29
        and     v9.16b, v12.16b, v0.16b
        usra    v9.2d, v10.2d, #29
        and     v10.16b, v13.16b, v0.16b
        usra    v10.2d, v12.2d, #29
        and     v12.16b, v20.16b, v0.16b
        usra    v12.2d, v13.2d, #29
        and     v13.16b, v21.16b, v0.16b
        usra    v13.2d, v20.2d, #29
        and     v15.16b, v22.16b, v0.16b
        usra    v15.2d, v21.2d, #29
        and     v16.16b, v23.16b, v0.16b
        usra    v16.2d, v22.2d, #29
        and     v17.16b, v24.16b, v0.16b
        usra    v17.2d, v23.2d, #29
        and     v18.16b, v25.16b, v0.16b
        usra    v18.2d, v24.2d, #29
        and     v19.16b, v26.16b, v1.16b
        usra    v19.2d, v25.2d, #29
        usra    v11.2d, v26.2d, #28
        and     v20.16b, v11.16b, v0.16b
        and     v21.16b, v14.16b, v0.16b
        usra    v21.2d, v11.2d, #29
        and     v11.16b, v2.16b, v0.16b
        usra    v11.2d, v14.2d, #29
        and     v14.16b, v3.16b, v0.16b
        usra    v14.2d, v2.2d, #29
        and     v2.16b, v4.16b, v0.16b
        usra    v2.2d, v3.2d, #29
        and     v3.16b, v5.16b, v0.16b
        usra    v3.2d, v4.2d, #29
        and     v4.16b, v6.16b, v0.16b
        usra    v4.2d, v5.2d, #29
        and     v5.16b, v7.16b, v0.16b
        usra    v5.2d, v6.2d, #29
        and     v6.16b, v8.16b, v0.16b
        usra    v6.2d, v7.2d, #29
        and     v7.16b, v9.16b, v0.16b
        usra    v7.2d, v8.2d, #29
        and     v8.16b, v10.16b, v0.16b
        usra    v8.2d, v9.2d, #29
        and     v9.16b, v12.16b, v0.16b
        usra    v9.2d, v10.2d, #29
        and     v10.16b, v13.16b, v0.16b
        usra    v10.2d, v12.2d, #29
        and     v12.16b, v15.16b, v0.16b
        usra    v12.2d, v13.2d, #29
        and     v13.16b, v16.16b, v0.16b
        usra    v13.2d, v15.2d, #29
        and     v15.16b, v17.16b, v0.16b
        usra    v15.2d, v16.2d, #29
        and     v0.16b, v18.16b, v0.16b
        usra    v0.2d, v17.2d, #29
        and     v1.16b, v19.16b, v1.16b
        usra    v1.2d, v18.2d, #29
        usra    v20.2d, v19.2d, #28
        shl     v16.2d, v21.2d, #29
        add     v16.2d, v20.2d, v16.2d
        shl     v14.2d, v14.2d, #29
        add     v11.2d, v11.2d, v14.2d
        shl     v3.2d, v3.2d, #29
        add     v2.2d, v2.2d, v3.2d
        shl     v3.2d, v5.2d, #29
        add     v3.2d, v4.2d, v3.2d
        shl     v4.2d, v7.2d, #29
        add     v4.2d, v6.2d, v4.2d
        shl     v5.2d, v9.2d, #29
        add     v5.2d, v8.2d, v5.2d
        shl     v6.2d, v12.2d, #29
        add     v6.2d, v10.2d, v6.2d
        shl     v7.2d, v15.2d, #29
        add     v7.2d, v13.2d, v7.2d
        shl     v1.2d, v1.2d, #29
        add     v0.2d, v0.2d, v1.2d
        trn1    v1.2d, v16.2d, v11.2d
        trn2    v8.2d, v16.2d, v11.2d
        trn1    v9.2d, v2.2d, v3.2d
        trn2    v2.2d, v2.2d, v3.2d
        add     x1, sp, #1056
        stp     q1, q9, [x1, #0]
        add     x1, sp, #1136
        stp     q8, q2, [x1, #0]
        trn1    v1.2d, v4.2d, v5.2d
        trn2    v2.2d, v4.2d, v5.2d
        trn1    v3.2d, v6.2d, v7.2d
        trn2    v4.2d, v6.2d, v7.2d
        add     x1, sp, #1088
        ldp     x2, x4, [x0]
        ldp     x5, x6, [x0, #16]
        stp     q1, q3, [x1, #0]
        add     x1, sp, #1168
        stp     q2, q4, [x1, #0]
        str     d0, [sp, #1120]
        ext     v0.16b, v0.16b, v0.16b, #8
        str     d0, [sp, #1200]
        ldp     x1, x7, [x0, #32]
        ldp     x8, x9, [x0, #48]
        ldr     x0, [x0, #64]
        ldr     x10, [sp, #152]
        ldp     x11, x12, [x10]
        ldp     x13, x14, [x10, #16]
        ldp     x15, x16, [x10, #32]
        ldp     x17, x19, [x10, #48]
        ldr     x10, [x10, #64]
        mul     x20, x4, x12
        umulh   x21, x4, x12
        stp     x20, x21, [sp, #0]
        mul     x22, x5, x13
        umulh   x23, x5, x13
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x6, x14
        umulh   x23, x6, x14
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x1, x15
        umulh   x23, x1, x15
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x7, x16
        umulh   x23, x7, x16
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x8, x17
        umulh   x23, x8, x17
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x19
        umulh   x23, x9, x19
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x0, x10
        umulh   x23, x0, x10
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x2, x11
        umulh   x23, x2, x11
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x4, x0
        sub     x23, x10, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x9
        sub     x25, x19, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x8
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x1, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x5, x0
        sub     x25, x10, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x6, x9
        sub     x27, x19, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x1, x8
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x2, x4
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldp     x23, x24, [sp, #16]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x6, x0
        sub     x24, x10, x14
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x1, x9
        sub     x26, x19, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x7, x8
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x2, x5
        sub     x26, x13, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x1, x0
        sub     x25, x10, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x7, x9
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x2, x6
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x5
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #192]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x7, x0
        sub     x24, x10, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x19, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x2, x1
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x6
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x8, x0
        sub     x25, x10, x17
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x2, x7
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x1
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x5, x6
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #208]
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x9, x0
        sub     x24, x10, x19
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x2, x8
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x7
        sub     x26, x16, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x5, x1
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x2, x9
        sub     x25, x19, x11
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x4, x8
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x5, x7
        sub     x27, x16, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x1, x6, x1
        sub     x15, x15, x14
        mul     x25, x1, x15
        smulh   x1, x1, x15
        adds    x15, x26, x25
        adc     x1, x23, x1
        adds    x15, x15, x20
        adc     x1, x1, x21
        adds    x15, x15, x22
        adc     x1, x1, xzr
        and     x22, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x1, x15, x1, lsl #6
        stp     x24, x22, [sp, #224]
        ldp     x15, x22, [sp, #112]
        subs    x15, x20, x15
        sbc     x20, x21, x22
        sub     x0, x2, x0
        sub     x2, x10, x11
        mul     x10, x0, x2
        smulh   x0, x0, x2
        sub     x2, x4, x9
        sub     x4, x19, x12
        mul     x9, x2, x4
        smulh   x2, x2, x4
        adds    x4, x10, x9
        adc     x0, x0, x2
        sub     x2, x5, x8
        sub     x5, x17, x13
        mul     x8, x2, x5
        smulh   x2, x2, x5
        adds    x4, x4, x8
        adc     x0, x0, x2
        sub     x2, x6, x7
        sub     x5, x16, x14
        mul     x6, x2, x5
        smulh   x2, x2, x5
        adds    x4, x4, x6
        adc     x0, x0, x2
        adds    x2, x4, x15
        adc     x0, x0, x20
        adds    x1, x2, x1
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x4, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x4, x0
        stp     x1, x0, [sp, #176]
        str     x2, [sp, #240]
        add     x0, sp, #1056
        ldp     x1, x2, [x0]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #32]
        ldp     x8, x9, [x0, #48]
        ldr     x0, [x0, #64]
        add     x10, sp, #464
        ldp     x11, x12, [x10]
        ldp     x13, x14, [x10, #16]
        ldp     x15, x16, [x10, #32]
        ldp     x17, x19, [x10, #48]
        ldr     x10, [x10, #64]
        mul     x20, x2, x12
        umulh   x21, x2, x12
        stp     x20, x21, [sp, #0]
        mul     x22, x4, x13
        umulh   x23, x4, x13
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x5, x14
        umulh   x23, x5, x14
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x6, x15
        umulh   x23, x6, x15
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x7, x16
        umulh   x23, x7, x16
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x8, x17
        umulh   x23, x8, x17
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x19
        umulh   x23, x9, x19
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x0, x10
        umulh   x23, x0, x10
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x1, x11
        umulh   x23, x1, x11
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x2, x0
        sub     x23, x10, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x9
        sub     x25, x19, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x4, x0
        sub     x25, x10, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x5, x9
        sub     x27, x19, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x6, x8
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x2
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldp     x23, x24, [sp, #16]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x5, x0
        sub     x24, x10, x14
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x6, x9
        sub     x26, x19, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x7, x8
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x1, x4
        sub     x26, x13, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x6, x0
        sub     x25, x10, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x7, x9
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x5
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x2, x4
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #264]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x7, x0
        sub     x24, x10, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x19, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x1, x6
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x2, x5
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x8, x0
        sub     x25, x10, x17
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x7
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x2, x6
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x5
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #280]
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x9, x0
        sub     x24, x10, x19
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x1, x8
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x2, x7
        sub     x26, x16, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x6
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x1, x9
        sub     x25, x19, x11
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x2, x8
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x4, x7
        sub     x27, x16, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x6, x5, x6
        sub     x15, x15, x14
        mul     x25, x6, x15
        smulh   x6, x6, x15
        adds    x15, x26, x25
        adc     x6, x23, x6
        adds    x15, x15, x20
        adc     x6, x6, x21
        adds    x15, x15, x22
        adc     x6, x6, xzr
        and     x22, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x6, x15, x6, lsl #6
        stp     x24, x22, [sp, #296]
        ldp     x15, x22, [sp, #112]
        subs    x15, x20, x15
        sbc     x20, x21, x22
        sub     x0, x1, x0
        sub     x1, x10, x11
        mul     x10, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x9
        sub     x2, x19, x12
        mul     x9, x1, x2
        smulh   x1, x1, x2
        adds    x2, x10, x9
        adc     x0, x0, x1
        sub     x1, x4, x8
        sub     x4, x17, x13
        mul     x8, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x8
        adc     x0, x0, x1
        sub     x1, x5, x7
        sub     x4, x16, x14
        mul     x5, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x15
        adc     x0, x0, x20
        adds    x1, x1, x6
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x4, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x4, x0
        stp     x1, x0, [sp, #248]
        str     x2, [sp, #312]
        mov     x0, #0xffffffffffffffc
        mov     x1, #0x7fffffffffffffc
        add     x2, sp, #1136
        ldp     x4, x5, [x2]
        ldp     x6, x7, [x2, #16]
        ldp     x8, x9, [x2, #32]
        ldp     x10, x11, [x2, #48]
        ldr     x2, [x2, #64]
        ldp     x12, x13, [sp, #176]
        ldp     x14, x15, [sp, #192]
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #224]
        ldr     x21, [sp, #240]
        ldp     x22, x23, [sp, #248]
        ldp     x24, x25, [sp, #264]
        ldp     x26, x27, [sp, #280]
        ldp     x28, x29, [sp, #296]
        ldr     x30, [sp, #312]
        add     x4, x4, x0
        sub     x4, x4, x12
        sub     x4, x4, x22
        add     x5, x5, x0
        sub     x5, x5, x13
        sub     x5, x5, x23
        add     x6, x6, x0
        sub     x6, x6, x14
        sub     x6, x6, x24
        add     x7, x7, x0
        sub     x7, x7, x15
        sub     x7, x7, x25
        add     x8, x8, x0
        sub     x8, x8, x16
        sub     x8, x8, x26
        add     x9, x9, x0
        sub     x9, x9, x17
        sub     x9, x9, x27
        add     x10, x10, x0
        sub     x10, x10, x19
        sub     x10, x10, x28
        add     x0, x11, x0
        sub     x0, x0, x20
        sub     x0, x0, x29
        add     x1, x2, x1
        sub     x1, x1, x21
        sub     x1, x1, x30
        and     x2, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x4, x5, x4
        and     x5, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x4, x6, x4
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x4, x7, x4
        and     x7, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        stp     x6, x7, [sp, #336]
        add     x4, x8, x4
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x4, x9, x4
        and     x7, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        stp     x6, x7, [sp, #352]
        add     x4, x10, x4
        and     x6, x4, #0x3ffffffffffffff
        lsr     x4, x4, #58
        add     x0, x0, x4
        and     x4, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        stp     x6, x4, [sp, #368]
        add     x0, x1, x0
        and     x1, x0, #0x1ffffffffffffff
        lsr     x0, x0, #57
        add     x0, x2, x0
        and     x2, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x5, x0
        stp     x2, x0, [sp, #320]
        str     x1, [sp, #384]
        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        ldp     x2, x4, [sp, #248]
        ldp     x5, x6, [sp, #176]
        add     x2, x2, x0
        sub     x2, x2, x5
        add     x4, x4, x0
        sub     x4, x4, x6
        ldp     x5, x6, [sp, #264]
        ldp     x7, x8, [sp, #192]
        add     x5, x5, x0
        sub     x5, x5, x7
        add     x6, x6, x0
        sub     x6, x6, x8
        ldp     x7, x8, [sp, #280]
        ldp     x9, x10, [sp, #208]
        add     x7, x7, x0
        sub     x7, x7, x9
        add     x8, x8, x0
        sub     x8, x8, x10
        ldp     x9, x10, [sp, #296]
        ldp     x11, x12, [sp, #224]
        add     x9, x9, x0
        sub     x9, x9, x11
        add     x0, x10, x0
        sub     x0, x0, x12
        ldr     x10, [sp, #312]
        ldr     x11, [sp, #240]
        add     x1, x10, x1
        sub     x1, x1, x11
        ldr     x10, [sp, #152]
        ldp     x11, x12, [x10, #72]
        ldp     x13, x14, [x10, #88]
        ldp     x15, x16, [x10, #104]
        ldp     x17, x19, [x10, #120]
        ldr     x10, [x10, #136]
        mul     x20, x4, x12
        umulh   x21, x4, x12
        stp     x20, x21, [sp, #0]
        mul     x22, x5, x13
        umulh   x23, x5, x13
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x6, x14
        umulh   x23, x6, x14
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x7, x15
        umulh   x23, x7, x15
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x8, x16
        umulh   x23, x8, x16
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x17
        umulh   x23, x9, x17
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x0, x19
        umulh   x23, x0, x19
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x1, x10
        umulh   x23, x1, x10
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x2, x11
        umulh   x23, x2, x11
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x4, x1
        sub     x23, x10, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x0
        sub     x25, x19, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x9
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x5, x1
        sub     x25, x10, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x6, x0
        sub     x27, x19, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x7, x9
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x2, x4
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldp     x23, x24, [sp, #16]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x6, x1
        sub     x24, x10, x14
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x7, x0
        sub     x26, x19, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x2, x5
        sub     x26, x13, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x7, x1
        sub     x25, x10, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x8, x0
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x2, x6
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x5
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #264]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x8, x1
        sub     x24, x10, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x9, x0
        sub     x26, x19, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x2, x7
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x6
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x9, x1
        sub     x25, x10, x17
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x2, x8
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x7
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x5, x6
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #280]
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x0, x1
        sub     x24, x10, x19
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x2, x9
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x8
        sub     x26, x16, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x5, x7
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x2, x0
        sub     x25, x19, x11
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x4, x9
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x5, x8
        sub     x27, x16, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x7, x6, x7
        sub     x15, x15, x14
        mul     x25, x7, x15
        smulh   x7, x7, x15
        adds    x15, x26, x25
        adc     x7, x23, x7
        adds    x15, x15, x20
        adc     x7, x7, x21
        adds    x15, x15, x22
        adc     x7, x7, xzr
        and     x22, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x7, x15, x7, lsl #6
        stp     x24, x22, [sp, #296]
        ldp     x15, x22, [sp, #112]
        subs    x15, x20, x15
        sbc     x20, x21, x22
        sub     x1, x2, x1
        sub     x2, x10, x11
        mul     x10, x1, x2
        smulh   x1, x1, x2
        sub     x0, x4, x0
        sub     x2, x19, x12
        mul     x4, x0, x2
        smulh   x0, x0, x2
        adds    x2, x10, x4
        adc     x0, x1, x0
        sub     x1, x5, x9
        sub     x4, x17, x13
        mul     x5, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x5
        adc     x0, x0, x1
        sub     x1, x6, x8
        sub     x4, x16, x14
        mul     x5, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x15
        adc     x0, x0, x20
        adds    x1, x1, x7
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x4, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x4, x0
        stp     x1, x0, [sp, #248]
        str     x2, [sp, #312]
        add     x0, sp, #976
        ldp     x1, x2, [x0]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #32]
        ldp     x8, x9, [x0, #48]
        ldr     x0, [x0, #64]
        mov     x10, #0x7fffffffffffffe
        mov     x11, #0x3fffffffffffffe
        ldp     x12, x13, [sp, #176]
        ldp     x14, x15, [sp, #320]
        add     x12, x12, x10
        sub     x12, x12, x14
        add     x13, x13, x10
        sub     x13, x13, x15
        ldp     x14, x15, [sp, #192]
        ldp     x16, x17, [sp, #336]
        add     x14, x14, x10
        sub     x14, x14, x16
        add     x15, x15, x10
        sub     x15, x15, x17
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #352]
        add     x16, x16, x10
        sub     x16, x16, x19
        add     x17, x17, x10
        sub     x17, x17, x20
        ldp     x19, x20, [sp, #224]
        ldp     x21, x22, [sp, #368]
        add     x19, x19, x10
        sub     x19, x19, x21
        add     x10, x20, x10
        sub     x10, x10, x22
        ldr     x20, [sp, #240]
        ldr     x21, [sp, #384]
        add     x11, x20, x11
        sub     x11, x11, x21
        mul     x20, x2, x13
        umulh   x21, x2, x13
        stp     x20, x21, [sp, #0]
        mul     x22, x4, x14
        umulh   x23, x4, x14
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x5, x15
        umulh   x23, x5, x15
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x6, x16
        umulh   x23, x6, x16
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x7, x17
        umulh   x23, x7, x17
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x8, x19
        umulh   x23, x8, x19
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x10
        umulh   x23, x9, x10
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x0, x11
        umulh   x23, x0, x11
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x1, x12
        umulh   x23, x1, x12
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x2, x0
        sub     x23, x11, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x9
        sub     x25, x10, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x19, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x4, x0
        sub     x25, x11, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x5, x9
        sub     x27, x10, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x6, x8
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x2
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        ldr     x26, [sp, #256]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        add     x22, x22, x26
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldp     x23, x24, [sp, #16]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x5, x0
        sub     x24, x11, x15
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x6, x9
        sub     x26, x10, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x7, x8
        sub     x26, x19, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x1, x4
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        ldr     x25, [sp, #264]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        add     x22, x22, x25
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x6, x0
        sub     x25, x11, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x7, x9
        sub     x27, x10, x17
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x5
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x2, x4
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        ldr     x26, [sp, #272]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        add     x22, x22, x26
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        add     x23, sp, #464
        stp     x24, x25, [x23, #16]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x7, x0
        sub     x24, x11, x17
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x10, x19
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x1, x6
        sub     x26, x16, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x2, x5
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        ldr     x25, [sp, #280]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        add     x22, x22, x25
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x8, x0
        sub     x25, x11, x19
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x1, x7
        sub     x27, x17, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x2, x6
        sub     x27, x16, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x5
        sub     x27, x15, x14
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        ldr     x26, [sp, #288]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        add     x22, x22, x26
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        add     x23, sp, #464
        stp     x24, x25, [x23, #32]
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x9, x0
        sub     x24, x11, x10
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x1, x8
        sub     x26, x19, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x2, x7
        sub     x26, x17, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x6
        sub     x26, x16, x14
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        ldr     x25, [sp, #296]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        add     x22, x22, x25
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x1, x9
        sub     x25, x10, x12
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x2, x8
        sub     x27, x19, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x4, x7
        sub     x27, x17, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x6, x5, x6
        sub     x16, x16, x15
        mul     x25, x6, x16
        smulh   x6, x6, x16
        adds    x16, x26, x25
        adc     x6, x23, x6
        adds    x16, x16, x20
        adc     x6, x6, x21
        ldr     x23, [sp, #304]
        mov     x25, #0x7fffffffffffffe
        sub     x23, x25, x23
        add     x22, x22, x23
        adds    x16, x16, x22
        adc     x6, x6, xzr
        and     x22, x16, #0x3ffffffffffffff
        lsr     x16, x16, #58
        orr     x6, x16, x6, lsl #6
        add     x16, sp, #464
        stp     x24, x22, [x16, #48]
        ldp     x16, x22, [sp, #112]
        subs    x16, x20, x16
        sbc     x20, x21, x22
        sub     x0, x1, x0
        sub     x1, x11, x12
        mul     x11, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x9
        sub     x2, x10, x13
        mul     x9, x1, x2
        smulh   x1, x1, x2
        adds    x2, x11, x9
        adc     x0, x0, x1
        sub     x1, x4, x8
        sub     x4, x19, x14
        mul     x8, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x8
        adc     x0, x0, x1
        sub     x1, x5, x7
        sub     x4, x17, x15
        mul     x5, x1, x4
        smulh   x1, x1, x4
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x16
        adc     x0, x0, x20
        ldr     x2, [sp, #312]
        mov     x4, #0x3fffffffffffffe
        sub     x2, x4, x2
        add     x2, x6, x2
        adds    x1, x1, x2
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x4, [sp, #128]
        add     x0, x1, x0
        ldr     x1, [sp, #248]
        mov     x5, #0x7fffffffffffffe
        sub     x1, x5, x1
        add     x0, x0, x1
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x4, x0
        add     x4, sp, #464
        stp     x1, x0, [x4]
        str     x2, [x4, #64]
        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x4, x5, [x0, #160]
        ldp     x6, x7, [x0, #176]
        ldp     x8, x9, [x0, #192]
        ldr     x0, [x0, #208]
        orr     x10, x1, x2
        orr     x11, x4, x5
        orr     x12, x6, x7
        orr     x13, x8, x9
        orr     x10, x10, x11
        orr     x11, x12, x13
        orr     x10, x10, x11
        orr     x10, x10, x0
        and     x1, x1, x2
        and     x2, x4, x5
        and     x4, x6, x7
        and     x5, x8, x9
        and     x1, x1, x2
        and     x2, x4, x5
        and     x1, x1, x2
        eor     x1, x1, #0x3ffffffffffffff
        eor     x0, x0, #0x1ffffffffffffff
        orr     x0, x1, x0
        cmp     x10, #0
        ccmp    x0, #0, #4, ne
        cset    x0, ne
        ldr     x1, [sp, #160]
        ldp     x2, x4, [x1]
        orr     x2, x2, x4
        ldp     x4, x5, [x1, #16]
        orr     x4, x4, x5
        ldp     x5, x6, [x1, #32]
        orr     x5, x5, x6
        ldp     x6, x7, [x1, #48]
        orr     x6, x6, x7
        ldr     x1, [x1, #64]
        ldr     x7, [sp, #160]
        ldp     x8, x9, [x7, #72]
        orr     x8, x8, x9
        ldp     x9, x10, [x7, #88]
        orr     x9, x9, x10
        ldp     x10, x11, [x7, #104]
        orr     x10, x10, x11
        ldp     x11, x12, [x7, #120]
        orr     x11, x11, x12
        ldr     x7, [x7, #136]
        orr     x2, x2, x4
        orr     x4, x5, x6
        orr     x1, x1, x8
        orr     x5, x9, x10
        orr     x6, x11, x7
        orr     x2, x2, x4
        orr     x1, x1, x5
        orr     x1, x2, x1
        orr     x1, x1, x6
        cmp     x1, #0
        cset    x1, ne
        eor     x2, x1, #1
        orr     x0, x0, x2
        cmp     x1, x0
        ldp     x0, x1, [sp, #320]
        ldp     x2, x4, [sp, #336]
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        ldr     x9, [sp, #384]
        ldr     x10, [sp, #152]
        add     x11, sp, #608
        ldp     x12, x13, [x11]
        ldp     x14, x15, [x10]
        csel    x0, x14, x0, lo
        csel    x0, x12, x0, hi
        csel    x1, x15, x1, lo
        csel    x1, x13, x1, hi
        stp     x0, x1, [sp, #320]
        ldp     x0, x1, [x11, #16]
        ldp     x12, x13, [x10, #16]
        csel    x2, x12, x2, lo
        csel    x0, x0, x2, hi
        csel    x2, x13, x4, lo
        csel    x1, x1, x2, hi
        stp     x0, x1, [sp, #336]
        ldp     x0, x1, [x11, #32]
        ldp     x2, x4, [x10, #32]
        csel    x2, x2, x5, lo
        csel    x0, x0, x2, hi
        csel    x2, x4, x6, lo
        csel    x1, x1, x2, hi
        stp     x0, x1, [sp, #352]
        ldp     x0, x1, [x11, #48]
        ldp     x2, x4, [x10, #48]
        csel    x2, x2, x7, lo
        csel    x0, x0, x2, hi
        csel    x2, x4, x8, lo
        csel    x1, x1, x2, hi
        stp     x0, x1, [sp, #368]
        ldr     x0, [x11, #64]
        ldr     x1, [x10, #64]
        csel    x1, x1, x9, lo
        csel    x0, x0, x1, hi
        str     x0, [sp, #384]
        add     x0, sp, #464
        ldp     x1, x2, [x0]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #32]
        ldp     x8, x9, [x0, #48]
        ldr     x0, [x0, #64]
        add     x10, sp, #464
        ldr     x11, [sp, #152]
        add     x12, sp, #680
        ldp     x13, x14, [x12]
        ldp     x15, x16, [x11, #72]
        csel    x1, x15, x1, lo
        csel    x1, x13, x1, hi
        csel    x2, x16, x2, lo
        csel    x2, x14, x2, hi
        stp     x1, x2, [x10]
        ldp     x1, x2, [x12, #16]
        ldp     x13, x14, [x11, #88]
        csel    x4, x13, x4, lo
        csel    x1, x1, x4, hi
        csel    x4, x14, x5, lo
        csel    x2, x2, x4, hi
        stp     x1, x2, [x10, #16]
        ldp     x1, x2, [x12, #32]
        ldp     x4, x5, [x11, #104]
        csel    x4, x4, x6, lo
        csel    x1, x1, x4, hi
        csel    x4, x5, x7, lo
        csel    x2, x2, x4, hi
        stp     x1, x2, [x10, #32]
        ldp     x1, x2, [x12, #48]
        ldp     x4, x5, [x11, #120]
        csel    x4, x4, x8, lo
        csel    x1, x1, x4, hi
        csel    x4, x5, x9, lo
        csel    x2, x2, x4, hi
        stp     x1, x2, [x10, #48]
        ldr     x1, [x12, #64]
        ldr     x2, [x11, #136]
        csel    x0, x2, x0, lo
        csel    x0, x1, x0, hi
        str     x0, [x10, #64]
        add     x0, sp, #536
        ldp     x1, x2, [x0]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #32]
        ldp     x8, x9, [x0, #48]
        ldr     x0, [x0, #64]
        add     x10, sp, #536
        ldr     x11, [sp, #152]
        mov     x12, #1
        ldp     x13, x14, [x11, #144]
        csel    x1, x13, x1, lo
        csel    x1, x12, x1, hi
        csel    x2, x14, x2, lo
        csel    x2, xzr, x2, hi
        stp     x1, x2, [x10]
        ldp     x1, x2, [x11, #160]
        csel    x1, x1, x4, lo
        csel    x1, xzr, x1, hi
        csel    x2, x2, x5, lo
        csel    x2, xzr, x2, hi
        stp     x1, x2, [x10, #16]
        ldp     x1, x2, [x11, #176]
        csel    x1, x1, x6, lo
        csel    x1, xzr, x1, hi
        csel    x2, x2, x7, lo
        csel    x2, xzr, x2, hi
        stp     x1, x2, [x10, #32]
        ldp     x1, x2, [x11, #192]
        csel    x1, x1, x8, lo
        csel    x1, xzr, x1, hi
        csel    x2, x2, x9, lo
        csel    x2, xzr, x2, hi
        stp     x1, x2, [x10, #48]
        ldr     x1, [x11, #208]
        csel    x0, x1, x0, lo
        csel    x0, xzr, x0, hi
        str     x0, [x10, #64]
        ldr     x0, [sp, #144]
        ldp     x1, x2, [sp, #320]
        stp     x1, x2, [x0]
        ldp     x1, x2, [sp, #336]
        stp     x1, x2, [x0, #16]
        ldp     x1, x2, [sp, #352]
        stp     x1, x2, [x0, #32]
        ldp     x1, x2, [sp, #368]
        stp     x1, x2, [x0, #48]
        ldr     x1, [sp, #384]
        str     x1, [x0, #64]
        add     x1, sp, #464
        ldp     x2, x4, [x1]
        stp     x2, x4, [x0, #72]
        ldp     x2, x4, [x1, #16]
        stp     x2, x4, [x0, #88]
        ldp     x2, x4, [x1, #32]
        stp     x2, x4, [x0, #104]
        ldp     x2, x4, [x1, #48]
        stp     x2, x4, [x0, #120]
        ldr     x1, [x1, #64]
        str     x1, [x0, #136]
        add     x1, sp, #536
        ldp     x2, x4, [x1]
        stp     x2, x4, [x0, #144]
        ldp     x2, x4, [x1, #16]
        stp     x2, x4, [x0, #160]
        ldp     x2, x4, [x1, #32]
        stp     x2, x4, [x0, #176]
        ldp     x2, x4, [x1, #48]
        stp     x2, x4, [x0, #192]
        ldr     x1, [x1, #64]
        str     x1, [x0, #208]

// Restore stack and registers

        CFI_INC_SP(1216)
        CFI_STACKLOAD2(d14,d15,144)
        CFI_STACKLOAD2(d12,d13,128)
        CFI_STACKLOAD2(d10,d11,112)
        CFI_STACKLOAD2(d8,d9,96)
        CFI_STACKLOAD2(x29,x30,80)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,160)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_jmixadd)

// Convert a point (27 words) from saturated form, each coordinate < 2^521,
// to radix 2^58. Standard ARM ABI: X0 = output, X1 = input.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_fromsat)

        .balign 64
Lp521_jscalarmul_alt_fromsat:
        CFI_START
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x10, [x1, #64]
        and     x11, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x3, lsl #6
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #52
        orr     x3, x3, x4, lsl #12
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        lsr     x9, x9, #16
        orr     x9, x9, x10, lsl #48
        stp     x11, x2, [x0]
        stp     x3, x4, [x0, #16]
        stp     x5, x6, [x0, #32]
        stp     x7, x8, [x0, #48]
        str     x9, [x0, #64]
        ldp     x2, x3, [x1, #72]
        ldp     x4, x5, [x1, #88]
        ldp     x6, x7, [x1, #104]
        ldp     x8, x9, [x1, #120]
        ldr     x10, [x1, #136]
        and     x11, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x3, lsl #6
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #52
        orr     x3, x3, x4, lsl #12
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        lsr     x9, x9, #16
        orr     x9, x9, x10, lsl #48
        stp     x11, x2, [x0, #72]
        stp     x3, x4, [x0, #88]
        stp     x5, x6, [x0, #104]
        stp     x7, x8, [x0, #120]
        str     x9, [x0, #136]
        ldp     x2, x3, [x1, #144]
        ldp     x4, x5, [x1, #160]
        ldp     x6, x7, [x1, #176]
        ldp     x8, x9, [x1, #192]
        ldr     x1, [x1, #208]
        and     x10, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x3, lsl #6
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #52
        orr     x3, x3, x4, lsl #12
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        lsr     x9, x9, #16
        orr     x1, x9, x1, lsl #48
        stp     x10, x2, [x0, #144]
        stp     x3, x4, [x0, #160]
        stp     x5, x6, [x0, #176]
        stp     x7, x8, [x0, #192]
        str     x1, [x0, #208]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_fromsat)

// Convert a point (27 words) from radix 2^58 to saturated form, each
// coordinate fully reduced mod p_521. Standard ARM ABI: X0 = output,
// X1 = input.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_tosat)

        .balign 64
Lp521_jscalarmul_alt_tosat:
        CFI_START

        CFI_PUSH2(x19,x20)

        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x10, [x1, #64]
        add     x2, x2, #1
        lsl     x11, x4, #52
        lsr     x4, x4, #12
        lsl     x12, x6, #40
        lsr     x6, x6, #24
        lsl     x13, x8, #28
        lsr     x8, x8, #36
        lsl     x14, x10, #16
        lsr     x15, x3, #6
        lsl     x16, x5, #46
        lsr     x5, x5, #18
        lsl     x17, x7, #34
        lsr     x7, x7, #30
        lsl     x19, x9, #22
        lsr     x9, x9, #42
        lsr     x10, x10, #48
        orr     x10, x10, #0xfffffffffffffe00
        adds    x2, x2, x3, lsl #58
        adcs    x3, x11, x15
        adcs    x4, x4, x16
        adcs    x5, x12, x5
        adcs    x6, x6, x17
        adcs    x7, x13, x7
        adcs    x8, x8, x19
        adcs    x9, x14, x9
        adcs    x10, x10, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        and     x10, x10, #0x1ff
        stp     x2, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x6, x7, [x0, #32]
        stp     x8, x9, [x0, #48]
        str     x10, [x0, #64]
        ldp     x2, x3, [x1, #72]
        ldp     x4, x5, [x1, #88]
        ldp     x6, x7, [x1, #104]
        ldp     x8, x9, [x1, #120]
        ldr     x10, [x1, #136]
        add     x2, x2, #1
        lsl     x11, x4, #52
        lsr     x4, x4, #12
        lsl     x12, x6, #40
        lsr     x6, x6, #24
        lsl     x13, x8, #28
        lsr     x8, x8, #36
        lsl     x14, x10, #16
        lsr     x15, x3, #6
        lsl     x16, x5, #46
        lsr     x5, x5, #18
        lsl     x17, x7, #34
        lsr     x7, x7, #30
        lsl     x19, x9, #22
        lsr     x9, x9, #42
        lsr     x10, x10, #48
        orr     x10, x10, #0xfffffffffffffe00
        adds    x2, x2, x3, lsl #58
        adcs    x3, x11, x15
        adcs    x4, x4, x16
        adcs    x5, x12, x5
        adcs    x6, x6, x17
        adcs    x7, x13, x7
        adcs    x8, x8, x19
        adcs    x9, x14, x9
        adcs    x10, x10, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        and     x10, x10, #0x1ff
        stp     x2, x3, [x0, #72]
        stp     x4, x5, [x0, #88]
        stp     x6, x7, [x0, #104]
        stp     x8, x9, [x0, #120]
        str     x10, [x0, #136]
        ldp     x2, x3, [x1, #144]
        ldp     x4, x5, [x1, #160]
        ldp     x6, x7, [x1, #176]
        ldp     x8, x9, [x1, #192]
        ldr     x1, [x1, #208]
        add     x2, x2, #1
        lsl     x10, x4, #52
        lsr     x4, x4, #12
        lsl     x11, x6, #40
        lsr     x6, x6, #24
        lsl     x12, x8, #28
        lsr     x8, x8, #36
        lsl     x13, x1, #16
        lsr     x14, x3, #6
        lsl     x15, x5, #46
        lsr     x5, x5, #18
        lsl     x16, x7, #34
        lsr     x7, x7, #30
        lsl     x17, x9, #22
        lsr     x9, x9, #42
        lsr     x1, x1, #48
        orr     x1, x1, #0xfffffffffffffe00
        adds    x2, x2, x3, lsl #58
        adcs    x3, x10, x14
        adcs    x4, x4, x15
        adcs    x5, x11, x5
        adcs    x6, x6, x16
        adcs    x7, x12, x7
        adcs    x8, x8, x17
        adcs    x9, x13, x9
        adcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x1, x1, xzr
        and     x1, x1, #0x1ff
        stp     x2, x3, [x0, #144]
        stp     x4, x5, [x0, #160]
        stp     x6, x7, [x0, #176]
        stp     x8, x9, [x0, #192]
        str     x1, [x0, #208]

// Restore stack and registers

        CFI_POP2(x19,x20)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_tosat)

// Field multiplication z := x * y (mod p_521) in radix 2^58, the result
// not necessarily reduced but with the same limb bounds as the point
// coordinates. Standard ARM ABI: X0 = z, X1 = x, X2 = y.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_mul)

        .balign 64
Lp521_jscalarmul_alt_mul:
        CFI_START

        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_DEC_SP(144)

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldp     x9, x10, [x1, #48]
        ldr     x1, [x1, #64]
        ldp     x11, x12, [x2]
        ldp     x13, x14, [x2, #16]
        ldp     x15, x16, [x2, #32]
        ldp     x17, x19, [x2, #48]
        ldr     x2, [x2, #64]
        mul     x20, x4, x12
        umulh   x21, x4, x12
        stp     x20, x21, [sp, #0]
        mul     x22, x5, x13
        umulh   x23, x5, x13
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x6, x14
        umulh   x23, x6, x14
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x7, x15
        umulh   x23, x7, x15
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x8, x16
        umulh   x23, x8, x16
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x17
        umulh   x23, x9, x17
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x10, x19
        umulh   x23, x10, x19
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x1, x2
        umulh   x23, x1, x2
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x3, x11
        umulh   x23, x3, x11
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x4, x1
        sub     x23, x2, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x10
        sub     x25, x19, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x9
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x5, x1
        sub     x25, x2, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x6, x10
        sub     x27, x19, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x7, x9
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x3, x4
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldp     x23, x24, [sp, #16]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x6, x1
        sub     x24, x2, x14
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x7, x10
        sub     x26, x19, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x5
        sub     x26, x13, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x7, x1
        sub     x25, x2, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x8, x10
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x3, x6
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x5
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [x0, #16]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x8, x1
        sub     x24, x2, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x9, x10
        sub     x26, x19, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x7
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x6
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x9, x1
        sub     x25, x2, x17
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x3, x8
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x7
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x5, x6
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [x0, #32]
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x10, x1
        sub     x24, x2, x19
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x9
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x8
        sub     x26, x16, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x5, x7
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x3, x10
        sub     x25, x19, x11
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x4, x9
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x5, x8
        sub     x27, x16, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x7, x6, x7
        sub     x15, x15, x14
        mul     x25, x7, x15
        smulh   x7, x7, x15
        adds    x15, x26, x25
        adc     x7, x23, x7
        adds    x15, x15, x20
        adc     x7, x7, x21
        adds    x15, x15, x22
        adc     x7, x7, xzr
        and     x22, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x7, x15, x7, lsl #6
        stp     x24, x22, [x0, #48]
        ldp     x15, x22, [sp, #112]
        subs    x15, x20, x15
        sbc     x20, x21, x22
        sub     x1, x3, x1
        sub     x2, x2, x11
        mul     x3, x1, x2
        smulh   x1, x1, x2
        sub     x2, x4, x10
        sub     x4, x19, x12
        mul     x10, x2, x4
        smulh   x2, x2, x4
        adds    x3, x3, x10
        adc     x1, x1, x2
        sub     x2, x5, x9
        sub     x4, x17, x13
        mul     x5, x2, x4
        smulh   x2, x2, x4
        adds    x3, x3, x5
        adc     x1, x1, x2
        sub     x2, x6, x8
        sub     x4, x16, x14
        mul     x5, x2, x4
        smulh   x2, x2, x4
        adds    x3, x3, x5
        adc     x1, x1, x2
        adds    x2, x3, x15
        adc     x1, x1, x20
        adds    x2, x2, x7
        adc     x1, x1, xzr
        and     x3, x2, #0x1ffffffffffffff
        lsr     x2, x2, #57
        orr     x1, x2, x1, lsl #7
        ldp     x2, x4, [sp, #128]
        add     x1, x2, x1
        and     x2, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        add     x1, x4, x1
        stp     x2, x1, [x0]
        str     x3, [x0, #64]

// Restore stack and registers

        CFI_INC_SP(144)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_mul)

// Field squaring z := x^2 (mod p_521) in radix 2^58, as for the
// multiplication. Standard ARM ABI: X0 = z, X1 = x.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_sqr)

        .balign 64
Lp521_jscalarmul_alt_sqr:
        CFI_START

        CFI_PUSH2N(x19,x20,48)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)

        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x1, [x1, #64]
        lsl     x10, x3, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x9, #1
        lsl     x17, x1, #1
        mul     x19, x2, x2
        umulh   x20, x2, x2
        mul     x21, x10, x17
        umulh   x22, x10, x17
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x19, x19, x21
        adc     x20, x20, x22
        and     x21, x19, #0x3ffffffffffffff
        lsr     x19, x19, #58
        orr     x19, x19, x20, lsl #6
        mul     x20, x7, x14
        umulh   x7, x7, x14
        mul     x22, x2, x10
        umulh   x10, x2, x10
        adds    x20, x20, x22
        adc     x7, x7, x10
        mul     x10, x11, x17
        umulh   x22, x11, x17
        adds    x10, x20, x10
        adc     x7, x7, x22
        mul     x20, x12, x16
        umulh   x22, x12, x16
        adds    x10, x10, x20
        adc     x7, x7, x22
        mul     x20, x13, x15
        umulh   x22, x13, x15
        adds    x10, x10, x20
        adc     x7, x7, x22
        adds    x10, x10, x19
        adc     x7, x7, xzr
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x7, x10, x7, lsl #6
        mul     x10, x3, x3
        umulh   x20, x3, x3
        mul     x22, x2, x11
        umulh   x23, x2, x11
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x12, x17
        umulh   x23, x12, x17
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x13, x16
        umulh   x23, x13, x16
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        adds    x10, x10, x22
        adc     x20, x20, x23
        adds    x7, x10, x7
        adc     x10, x20, xzr
        and     x20, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x10, lsl #6
        mul     x10, x8, x15
        umulh   x8, x8, x15
        mul     x22, x2, x12
        umulh   x23, x2, x12
        adds    x10, x10, x22
        adc     x8, x8, x23
        mul     x22, x3, x11
        umulh   x11, x3, x11
        adds    x10, x10, x22
        adc     x8, x8, x11
        mul     x11, x13, x17
        umulh   x22, x13, x17
        adds    x10, x10, x11
        adc     x8, x8, x22
        mul     x11, x14, x16
        umulh   x22, x14, x16
        adds    x10, x10, x11
        adc     x8, x8, x22
        adds    x7, x10, x7
        adc     x8, x8, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x20, x10, [x0, #16]
        mul     x8, x4, x4
        umulh   x10, x4, x4
        mul     x11, x2, x13
        umulh   x20, x2, x13
        adds    x8, x8, x11
        adc     x10, x10, x20
        mul     x11, x3, x12
        umulh   x20, x3, x12
        adds    x8, x8, x11
        adc     x10, x10, x20
        mul     x11, x14, x17
        umulh   x20, x14, x17
        adds    x8, x8, x11
        adc     x10, x10, x20
        mul     x11, x15, x16
        umulh   x20, x15, x16
        adds    x8, x8, x11
        adc     x10, x10, x20
        adds    x7, x8, x7
        adc     x8, x10, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x9, x16
        umulh   x9, x9, x16
        mul     x11, x2, x14
        umulh   x20, x2, x14
        adds    x8, x8, x11
        adc     x9, x9, x20
        mul     x11, x3, x13
        umulh   x20, x3, x13
        adds    x8, x8, x11
        adc     x9, x9, x20
        mul     x11, x4, x12
        umulh   x12, x4, x12
        adds    x8, x8, x11
        adc     x9, x9, x12
        mul     x11, x15, x17
        umulh   x12, x15, x17
        adds    x8, x8, x11
        adc     x9, x9, x12
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x10, x9, [x0, #32]
        mul     x8, x5, x5
        umulh   x9, x5, x5
        mul     x10, x2, x15
        umulh   x11, x2, x15
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x3, x14
        umulh   x11, x3, x14
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x4, x13
        umulh   x11, x4, x13
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x16, x17
        umulh   x11, x16, x17
        adds    x8, x8, x10
        adc     x9, x9, x11
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x1, x17
        umulh   x1, x1, x17
        mul     x10, x2, x16
        umulh   x11, x2, x16
        adds    x8, x8, x10
        adc     x1, x1, x11
        mul     x10, x3, x15
        umulh   x11, x3, x15
        adds    x8, x8, x10
        adc     x1, x1, x11
        mul     x10, x4, x14
        umulh   x11, x4, x14
        adds    x8, x8, x10
        adc     x1, x1, x11
        mul     x10, x5, x13
        umulh   x11, x5, x13
        adds    x8, x8, x10
        adc     x1, x1, x11
        adds    x7, x8, x7
        adc     x1, x1, xzr
        and     x8, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x1, x7, x1, lsl #6
        stp     x9, x8, [x0, #48]
        mul     x7, x6, x6
        umulh   x6, x6, x6
        mul     x8, x2, x17
        umulh   x2, x2, x17
        adds    x7, x7, x8
        adc     x2, x6, x2
        mul     x6, x3, x16
        umulh   x3, x3, x16
        adds    x6, x7, x6
        adc     x2, x2, x3
        mul     x3, x4, x15
        umulh   x4, x4, x15
        adds    x3, x6, x3
        adc     x2, x2, x4
        mul     x4, x5, x14
        umulh   x5, x5, x14
        adds    x3, x3, x4
        adc     x2, x2, x5
        adds    x1, x3, x1
        adc     x2, x2, xzr
        and     x3, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x1, x1, x2, lsl #7
        add     x1, x21, x1
        and     x2, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        add     x1, x19, x1
        stp     x2, x1, [x0]
        str     x3, [x0, #64]

// Restore stack and registers

        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,48)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_sqr)

// Convert a field element from saturated form (< 2^521) to radix 2^58.
// Standard ARM ABI: X0 = output, X1 = input.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_fromsat1)

        .balign 64
Lp521_jscalarmul_alt_fromsat1:
        CFI_START
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x1, [x1, #64]
        and     x10, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x3, lsl #6
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #52
        orr     x3, x3, x4, lsl #12
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        lsr     x9, x9, #16
        orr     x1, x9, x1, lsl #48
        stp     x10, x2, [x0]
        stp     x3, x4, [x0, #16]
        stp     x5, x6, [x0, #32]
        stp     x7, x8, [x0, #48]
        str     x1, [x0, #64]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_fromsat1)

// Convert a field element from radix 2^58 to saturated form, fully
// reduced mod p_521. Standard ARM ABI: X0 = output, X1 = input.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_tosat1)

        .balign 64
Lp521_jscalarmul_alt_tosat1:
        CFI_START
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x1, [x1, #64]
        add     x2, x2, #1
        lsl     x10, x4, #52
        lsr     x4, x4, #12
        lsl     x11, x6, #40
        lsr     x6, x6, #24
        lsl     x12, x8, #28
        lsr     x8, x8, #36
        lsl     x13, x1, #16
        lsr     x14, x3, #6
        lsl     x15, x5, #46
        lsr     x5, x5, #18
        lsl     x16, x7, #34
        lsr     x7, x7, #30
        lsl     x17, x9, #22
        lsr     x9, x9, #42
        lsr     x1, x1, #48
        orr     x1, x1, #0xfffffffffffffe00
        adds    x2, x2, x3, lsl #58
        adcs    x3, x10, x14
        adcs    x4, x4, x15
        adcs    x5, x11, x5
        adcs    x6, x6, x16
        adcs    x7, x12, x7
        adcs    x8, x8, x17
        adcs    x9, x13, x9
        adcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x1, x1, xzr
        and     x1, x1, #0x1ff
        stp     x2, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x6, x7, [x0, #32]
        stp     x8, x9, [x0, #48]
        str     x1, [x0, #64]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_tosat1)

// ----------------------------------------------------------------------------
// Local copy of bignum_inv_p521, identical except for the labels
// ----------------------------------------------------------------------------

#undef N
#undef NSPACE
#undef car0
#undef car1
#undef d
#undef divstep59
#undef f
#undef g
#undef i
#undef m00
#undef m01
#undef m10
#undef m11
#undef movbig
#undef reg0
#undef reg1
#undef reg2
#undef reg3
#undef reg4
#undef res
#undef s00
#undef s01
#undef s10
#undef s11
#undef u
#undef v
#undef x
#undef z

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_inv_p521)

// Size in bytes of a 64-bit word

#define N 8

// Used for the return pointer

#define res x20

// Loop counter and d = 2 * delta value for divstep

#define i x21
#define d x22

// Registers used for matrix element magnitudes and signs

#define m00 x10
#define m01 x11
#define m10 x12
#define m11 x13
#define s00 x14
#define s01 x15
#define s10 x16
#define s11 x17

// Initial carries for combinations

#define car0 x9
#define car1 x19

// Input and output, plain registers treated according to pattern

#define reg0 x0, #0
#define reg1 x1, #0
#define reg2 x2, #0
#define reg3 x3, #0
#define reg4 x4, #0

#define x x1, #0
#define z x0, #0

// Pointer-offset pairs for temporaries on stack

#define f sp, #0
#define g sp, #(9*N)
#define u sp, #(18*N)
#define v sp, #(27*N)

// Total size to reserve on the stack

#define NSPACE 36*N

// Very similar to a subroutine call to the s2n-bignum word_divstep59.
// But different in register usage and returning the final matrix in
// registers as follows
//
// [ m00  m01]
// [ m10  m11]

#define divstep59()                                                     \
        and     x4, x2, #0xfffff __LF                                      \
        orr     x4, x4, #0xfffffe0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        asr     x5, x5, #1 __LF                                            \
        add     x8, x4, #0x100, lsl #12 __LF                               \
        sbfx    x8, x8, #21, #21 __LF                                      \
        mov     x11, #0x100000 __LF                                        \
        add     x11, x11, x11, lsl #21 __LF                                \
        add     x9, x4, x11 __LF                                           \
        asr     x9, x9, #42 __LF                                           \
        add     x10, x5, #0x100, lsl #12 __LF                              \
        sbfx    x10, x10, #21, #21 __LF                                    \
        add     x11, x5, x11 __LF                                          \
        asr     x11, x11, #42 __LF                                         \
        mul     x6, x8, x2 __LF                                            \
        mul     x7, x9, x3 __LF                                            \
        mul     x2, x10, x2 __LF                                           \
        mul     x3, x11, x3 __LF                                           \
        add     x4, x6, x7 __LF                                            \
        add     x5, x2, x3 __LF                                            \
        asr     x2, x4, #20 __LF                                           \
        asr     x3, x5, #20 __LF                                           \
        and     x4, x2, #0xfffff __LF                                      \
        orr     x4, x4, #0xfffffe0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        asr     x5, x5, #1 __LF                                            \
        add     x12, x4, #0x100, lsl #12 __LF                              \
        sbfx    x12, x12, #21, #21 __LF                                    \
        mov     x15, #0x100000 __LF                                        \
        add     x15, x15, x15, lsl #21 __LF                                \
        add     x13, x4, x15 __LF                                          \
        asr     x13, x13, #42 __LF                                         \
        add     x14, x5, #0x100, lsl #12 __LF                              \
        sbfx    x14, x14, #21, #21 __LF                                    \
        add     x15, x5, x15 __LF                                          \
        asr     x15, x15, #42 __LF                                         \
        mul     x6, x12, x2 __LF                                           \
        mul     x7, x13, x3 __LF                                           \
        mul     x2, x14, x2 __LF                                           \
        mul     x3, x15, x3 __LF                                           \
        add     x4, x6, x7 __LF                                            \
        add     x5, x2, x3 __LF                                            \
        asr     x2, x4, #20 __LF                                           \
        asr     x3, x5, #20 __LF                                           \
        and     x4, x2, #0xfffff __LF                                      \
        orr     x4, x4, #0xfffffe0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        mul     x2, x12, x8 __LF                                           \
        mul     x3, x12, x9 __LF                                           \
        mul     x6, x14, x8 __LF                                           \
        mul     x7, x14, x9 __LF                                           \
        madd    x8, x13, x10, x2 __LF                                      \
        madd    x9, x13, x11, x3 __LF                                      \
        madd    x16, x15, x10, x6 __LF                                     \
        madd    x17, x15, x11, x7 __LF                                     \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        asr     x5, x5, #1 __LF                                            \
        add     x12, x4, #0x100, lsl #12 __LF                              \
        sbfx    x12, x12, #22, #21 __LF                                    \
        mov     x15, #0x100000 __LF                                        \
        add     x15, x15, x15, lsl #21 __LF                                \
        add     x13, x4, x15 __LF                                          \
        asr     x13, x13, #43 __LF                                         \
        add     x14, x5, #0x100, lsl #12 __LF                              \
        sbfx    x14, x14, #22, #21 __LF                                    \
        add     x15, x5, x15 __LF                                          \
        asr     x15, x15, #43 __LF                                         \
        mneg    x2, x12, x8 __LF                                           \
        mneg    x3, x12, x9 __LF                                           \
        mneg    x4, x14, x8 __LF                                           \
        mneg    x5, x14, x9 __LF                                           \
        msub    m00, x13, x16, x2 __LF                                     \
        msub    m01, x13, x17, x3 __LF                                     \
        msub    m10, x15, x16, x4 __LF                                     \
        msub    m11, x15, x17, x5

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                            \
        movk    nn, n1, lsl #16 __LF                                   \
        movk    nn, n2, lsl #32 __LF                                   \
        movk    nn, n3, lsl #48

Lp521_jscalarmul_alt_bignum_inv_p521:
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_DEC_SP(NSPACE)

// Save the return pointer for the end so we can overwrite x0 later

        mov     res, x0

// Copy the prime p_521 = 2^521 - 1 into the f variable

        mov     x10, #0xFFFFFFFFFFFFFFFF
        stp     x10, x10, [f]
        stp     x10, x10, [f+16]
        stp     x10, x10, [f+32]
        stp     x10, x10, [f+48]
        mov     x11, #0x1FF
        str     x11, [f+64]

// Copy the input into the g variable, but reduce it strictly mod p_521
// so that g <= f as assumed in the bound proof. This code fragment is
// very similar to bignum_mod_p521_9 complete with carry condensation.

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

        stp     x10, x11, [g]
        stp     x12, x13, [g+16]
        stp     x14, x15, [g+32]
        stp     x16, x17, [g+48]
        str     x8, [g+64]

// Also maintain weakly reduced < 2*p_521 vector [u,v] such that
// [f,g] == x * 2^{1239-59*i} * [u,v] (mod p_521)
// starting with [p_521,x] == x * 2^{1239-59*0} * [0,2^-1239] (mod p_521)
// Note that because (2^{a+521} == 2^a) (mod p_521) we simply have
// (2^-1239 == 2^324) (mod p_521) so the constant initializer is simple.
//
// Based on the standard divstep bound, for inputs <= 2^b we need at least
// n >= (9437 * b + 1) / 4096. Since b is 521, that means 1201 iterations.
// Since we package divstep in multiples of 59 bits, we do 21 blocks of 59
// making *1239* total. (With a bit more effort we could avoid the full 59
// divsteps and use a shorter tail computation, but we keep it simple.)
// Hence, after the 21st iteration we have [f,g] == x * [u,v] and since
// |f| = 1 we get the modular inverse from u by flipping its sign with f.

        stp     xzr, xzr, [u]
        stp     xzr, xzr, [u+16]
        stp     xzr, xzr, [u+32]
        stp     xzr, xzr, [u+48]
        str     xzr, [u+64]

        mov     x10, #16
        stp     xzr, xzr, [v]
        stp     xzr, xzr, [v+16]
        stp     xzr, x10, [v+32]
        stp     xzr, xzr, [v+48]
        str     xzr, [v+64]

// Start of main loop. We jump into the middle so that the divstep
// portion is common to the special 21st iteration after a uniform
// first 20.

        mov     i, #21
        mov     d, #1
        b       Lp521_jscalarmul_alt_inv_midloop

Lp521_jscalarmul_alt_inv_loop:

// Separate the matrix elements into sign-magnitude pairs

        cmp     m00, xzr
        csetm   s00, mi
        cneg    m00, m00, mi

        cmp     m01, xzr
        csetm   s01, mi
        cneg    m01, m01, mi

        cmp     m10, xzr
        csetm   s10, mi
        cneg    m10, m10, mi

        cmp     m11, xzr
        csetm   s11, mi
        cneg    m11, m11, mi

// Adjust the initial values to allow for complement instead of negation
// This initial offset is the same for [f,g] and [u,v] compositions.
// Save it in stable registers for the [u,v] part and do [f,g] first.

        and     x0, m00, s00
        and     x1, m01, s01
        add     car0, x0, x1

        and     x0, m10, s10
        and     x1, m11, s11
        add     car1, x0, x1

// Now the computation of the updated f and g values. This maintains a
// 2-word carry between stages so we can conveniently insert the shift
// right by 59 before storing back, and not overwrite digits we need
// again of the old f and g values.
//
// Digit 0 of [f,g]

        ldr     x7, [f]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [g]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, car1, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        adc     x3, x3, x1

// Digit 1 of [f,g]

        ldr     x7, [f+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [g+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [f]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [g]

// Digit 2 of [f,g]

        ldr     x7, [f+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [g+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [f+N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [g+N]

// Digit 3 of [f,g]

        ldr     x7, [f+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [g+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [f+2*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [g+2*N]

// Digit 4 of [f,g]

        ldr     x7, [f+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [g+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [f+3*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [g+3*N]

// Digit 5 of [f,g]

        ldr     x7, [f+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [g+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [f+4*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [g+4*N]

// Digit 6 of [f,g]

        ldr     x7, [f+6*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [g+6*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [f+5*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [g+5*N]

// Digit 7 of [f,g]

        ldr     x7, [f+7*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [g+7*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [f+6*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [g+6*N]

// Digits 8 and 9 of [f,g]

        ldr     x7, [f+8*N]
        eor     x1, x7, s00
        asr     x3, x1, #63
        and     x3, x3, m00
        neg     x3, x3
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [g+8*N]
        eor     x1, x8, s01
        asr     x0, x1, #63
        and     x0, x0, m01
        sub     x3, x3, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [f+7*N]
        extr    x5, x3, x5, #59
        str     x5, [f+8*N]

        eor     x1, x7, s10
        asr     x5, x1, #63
        and     x5, x5, m10
        neg     x5, x5
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x5, x5, x1
        eor     x1, x8, s11
        asr     x0, x1, #63
        and     x0, x0, m11
        sub     x5, x5, x0
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        adc     x5, x5, x1
        extr    x4, x2, x4, #59
        str     x4, [g+7*N]
        extr    x2, x5, x2, #59
        str     x2, [g+8*N]

// Now the computation of the updated u and v values and their
// modular reductions. A very similar accumulation except that
// the top words of u and v are unsigned and we don't shift.
//
// Digit 0 of [u,v]

        ldr     x7, [u]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [v]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u]
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, car1, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        str     x5, [v]
        adc     x3, x3, x1

// Digit 1 of [u,v]

        ldr     x7, [u+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+N]
        adc     x6, x6, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        str     x3, [v+N]
        adc     x4, x4, x1

// Digit 2 of [u,v]

        ldr     x7, [u+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+2*N]
        adc     x5, x5, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x4, x4, x0
        str     x4, [v+2*N]
        adc     x2, x2, x1

// Digit 3 of [u,v]

        ldr     x7, [u+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [v+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        str     x5, [u+3*N]
        adc     x3, x3, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        str     x2, [v+3*N]
        adc     x6, x6, x1

// Digit 4 of [u,v]

        ldr     x7, [u+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [v+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        str     x3, [u+4*N]
        adc     x4, x4, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x6, x6, x0
        str     x6, [v+4*N]
        adc     x5, x5, x1

// Digit 5 of [u,v]

        ldr     x7, [u+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [v+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u+5*N]
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        str     x5, [v+5*N]
        adc     x3, x3, x1

// Digit 6 of [u,v]

        ldr     x7, [u+6*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+6*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+6*N]
        adc     x6, x6, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        str     x3, [v+6*N]
        adc     x4, x4, x1

// Digit 7 of [u,v]

        ldr     x7, [u+7*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+7*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+7*N]
        adc     x5, x5, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x4, x4, x0
        str     x4, [v+7*N]
        adc     x2, x2, x1

// Digits 8 and 9 of u (top is unsigned)

        ldr     x7, [u+8*N]
        eor     x1, x7, s00
        and     x3, s00, m00
        neg     x3, x3
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [v+8*N]
        eor     x1, x8, s01
        and     x0, s01, m01
        sub     x3, x3, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1

// Modular reduction of u, reloading as needed from u[0],...,u[7],x5,x3

        extr    x6, x3, x5, #9
        ldp     x0, x1, [u]
        add     x6, x6, x3, asr #63
        sub     x5, x5, x6, lsl #9
        adds    x0, x0, x6
        asr     x6, x6, #63
        adcs    x1, x1, x6
        stp     x0, x1, [u]
        ldp     x0, x1, [u+16]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [u+16]
        ldp     x0, x1, [u+32]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [u+32]
        ldp     x0, x1, [u+48]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [u+48]
        adc     x5, x5, x6
        str     x5, [u+64]

// Digits 8 and 9 of v (top is unsigned)

        eor     x1, x7, s10
        and     x5, s10, m10
        neg     x5, x5
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x5, x5, x1
        eor     x1, x8, s11
        and     x0, s11, m11
        sub     x5, x5, x0
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        adc     x5, x5, x1

// Modular reduction of v, reloading as needed from v[0],...,v[7],x2,x5

        extr    x6, x5, x2, #9
        ldp     x0, x1, [v]
        add     x6, x6, x5, asr #63
        sub     x2, x2, x6, lsl #9
        adds    x0, x0, x6
        asr     x6, x6, #63
        adcs    x1, x1, x6
        stp     x0, x1, [v]
        ldp     x0, x1, [v+16]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [v+16]
        ldp     x0, x1, [v+32]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [v+32]
        ldp     x0, x1, [v+48]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [v+48]
        adc     x2, x2, x6
        str     x2, [v+64]

Lp521_jscalarmul_alt_inv_midloop:

        mov     x1, d
        ldr     x2, [f]
        ldr     x3, [g]
        divstep59()
        mov     d, x1

// Next iteration

        subs    i, i, #1
        bne     Lp521_jscalarmul_alt_inv_loop

// The 21st and last iteration does not need anything except the
// u value and the sign of f; the latter can be obtained from the
// lowest word of f. So it's done differently from the main loop.
// Find the sign of the new f. For this we just need one digit
// since we know (for in-scope cases) that f is either +1 or -1.
// We don't explicitly shift right by 59 either, but looking at
// bit 63 (or any bit >= 60) of the unshifted result is enough
// to distinguish -1 from +1; this is then made into a mask.

        ldr     x0, [f]
        ldr     x1, [g]
        mul     x0, x0, m00
        madd    x1, x1, m01, x0
        asr     x0, x1, #63

// Now separate out the matrix into sign-magnitude pairs
// and adjust each one based on the sign of f.
//
// Note that at this point we expect |f|=1 and we got its
// sign above, so then since [f,0] == x * [u,v] (mod p_521)
// we want to flip the sign of u according to that of f.

        cmp     m00, xzr
        csetm   s00, mi
        cneg    m00, m00, mi
        eor     s00, s00, x0

        cmp     m01, xzr
        csetm   s01, mi
        cneg    m01, m01, mi
        eor     s01, s01, x0

        cmp     m10, xzr
        csetm   s10, mi
        cneg    m10, m10, mi
        eor     s10, s10, x0

        cmp     m11, xzr
        csetm   s11, mi
        cneg    m11, m11, mi
        eor     s11, s11, x0

// Adjust the initial value to allow for complement instead of negation

        and     x0, m00, s00
        and     x1, m01, s01
        add     car0, x0, x1

// Digit 0 of [u]

        ldr     x7, [u]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [v]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u]
        adc     x2, x2, x1

// Digit 1 of [u]

        ldr     x7, [u+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+N]
        adc     x6, x6, x1

// Digit 2 of [u]

        ldr     x7, [u+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+2*N]
        adc     x5, x5, x1

// Digit 3 of [u]

        ldr     x7, [u+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [v+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        str     x5, [u+3*N]
        adc     x3, x3, x1

// Digit 4 of [u]

        ldr     x7, [u+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [v+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        str     x3, [u+4*N]
        adc     x4, x4, x1

// Digit 5 of [u]

        ldr     x7, [u+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [v+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u+5*N]
        adc     x2, x2, x1

// Digit 6 of [u]

        ldr     x7, [u+6*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+6*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+6*N]
        adc     x6, x6, x1

// Digit 7 of [u]

        ldr     x7, [u+7*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+7*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+7*N]
        adc     x5, x5, x1

// Digits 8 and 9 of u (top is unsigned)

        ldr     x7, [u+8*N]
        eor     x1, x7, s00
        and     x3, s00, m00
        neg     x3, x3
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [v+8*N]
        eor     x1, x8, s01
        and     x0, s01, m01
        sub     x3, x3, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1

// Modular reduction of u, reloading as needed from u[0],...,u[7],x5,x3

        extr    x6, x3, x5, #9
        ldp     x10, x11, [u]
        add     x6, x6, x3, asr #63
        sub     x5, x5, x6, lsl #9
        adds    x10, x10, x6
        asr     x6, x6, #63
        adcs    x11, x11, x6
        ldp     x12, x13, [u+16]
        adcs    x12, x12, x6
        adcs    x13, x13, x6
        ldp     x14, x15, [u+32]
        adcs    x14, x14, x6
        adcs    x15, x15, x6
        ldp     x16, x17, [u+48]
        adcs    x16, x16, x6
        adcs    x17, x17, x6
        adc     x19, x5, x6

// Further strict reduction ready for the output, which just means
// a conditional subtraction of p_521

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

// Store it back to the final output

        stp     x0, x1, [res]
        stp     x2, x3, [res, #16]
        stp     x4, x5, [res, #32]
        stp     x6, x7, [res, #48]
        str     x8, [res, #64]

// Restore stack and registers

        CFI_INC_SP(NSPACE)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_inv_p521)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
