// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point addition on NIST curve P-384 in Jacobian coordinates
//
//    extern void p384_jadd_alt(uint64_t p3[static 18],
//                              const uint64_t p1[static 18],
//                              const uint64_t p2[static 18]);
//
// Does p3 := p1 + p2 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
//
// Standard ARM ABI: X0 = p3, X1 = p1, X2 = p2
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jadd_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jadd_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jadd_alt)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48

// Stable homes for input arguments during main code sequence

#define input_z x0
#define input_x x26
#define input_y x27

// Pointer-offset pairs for inputs and outputs

#define x_1 input_x, #0
#define y_1 input_x, #NUMSIZE
#define z_1 input_x, #(2*NUMSIZE)

#define x_2 input_y, #0
#define y_2 input_y, #NUMSIZE
#define z_2 input_y, #(2*NUMSIZE)

#define x_3 input_z, #0
#define y_3 input_z, #NUMSIZE
#define z_3 input_z, #(2*NUMSIZE)

// Pointer-offset pairs for temporaries, with some aliasing
// #NSPACE is the total stack needed for these temporaries

#define z1sq sp, #(NUMSIZE*0)
#define ww sp, #(NUMSIZE*0)
#define resx sp, #(NUMSIZE*0)

#define yd sp, #(NUMSIZE*1)
#define y2a sp, #(NUMSIZE*1)

#define x2a sp, #(NUMSIZE*2)
#define zzx2 sp, #(NUMSIZE*2)

#define zz sp, #(NUMSIZE*3)
#define t1 sp, #(NUMSIZE*3)

#define t2 sp, #(NUMSIZE*4)
#define x1a sp, #(NUMSIZE*4)
#define zzx1 sp, #(NUMSIZE*4)
#define resy sp, #(NUMSIZE*4)

#define xd sp, #(NUMSIZE*5)
#define z2sq sp, #(NUMSIZE*5)
#define resz sp, #(NUMSIZE*5)

#define y1a sp, #(NUMSIZE*6)

#define NSPACE NUMSIZE*7

// Corresponds exactly to bignum_mul_p384_alt

#define mul_p384(P0,P1,P2)                      \
        ldp     x3, x4, [P1] __LF                  \
        ldp     x5, x6, [P1+16] __LF               \
        ldp     x7, x8, [P2] __LF                  \
        mov     x10, #1 __LF                       \
        ldp     x1, x11, [P1+32] __LF              \
        ldp     x12, x13, [P2+16] __LF             \
        ldp     x2, x14, [P2+32] __LF              \
        mul     x15, x4, x7 __LF                   \
        umulh   x16, x3, x7 __LF                   \
        mul     x17, x5, x7 __LF                   \
        umulh   x19, x4, x7 __LF                   \
        umulh   x20, x5, x7 __LF                   \
        mul     x21, x3, x8 __LF                   \
        mul     x22, x4, x8 __LF                   \
        adds    x15, x15, x16 __LF                 \
        adcs    x16, x17, x19 __LF                 \
        mul     x17, x6, x7 __LF                   \
        adcs    x17, x17, x20 __LF                 \
        mul     x19, x1, x7 __LF                   \
        umulh   x20, x6, x7 __LF                   \
        adcs    x19, x19, x20 __LF                 \
        mul     x20, x11, x7 __LF                  \
        umulh   x23, x1, x7 __LF                   \
        adcs    x20, x20, x23 __LF                 \
        umulh   x23, x11, x7 __LF                  \
        adc     x23, x23, xzr __LF                 \
        mul     x24, x5, x8 __LF                   \
        adds    x15, x15, x21 __LF                 \
        adcs    x16, x16, x22 __LF                 \
        adcs    x17, x17, x24 __LF                 \
        mul     x21, x6, x8 __LF                   \
        adcs    x19, x19, x21 __LF                 \
        mul     x21, x1, x8 __LF                   \
        adcs    x20, x20, x21 __LF                 \
        mul     x21, x11, x8 __LF                  \
        adcs    x21, x23, x21 __LF                 \
        adc     x22, xzr, xzr __LF                 \
        mul     x23, x3, x12 __LF                  \
        mul     x24, x4, x12 __LF                  \
        umulh   x25, x3, x8 __LF                   \
        adds    x16, x16, x25 __LF                 \
        umulh   x25, x4, x8 __LF                   \
        adcs    x17, x17, x25 __LF                 \
        umulh   x25, x5, x8 __LF                   \
        adcs    x19, x19, x25 __LF                 \
        umulh   x25, x6, x8 __LF                   \
        adcs    x20, x20, x25 __LF                 \
        umulh   x25, x1, x8 __LF                   \
        adcs    x21, x21, x25 __LF                 \
        umulh   x8, x11, x8 __LF                   \
        adc     x8, x22, x8 __LF                   \
        adds    x16, x16, x23 __LF                 \
        adcs    x17, x17, x24 __LF                 \
        mul     x22, x5, x12 __LF                  \
        adcs    x19, x19, x22 __LF                 \
        mul     x22, x6, x12 __LF                  \
        adcs    x20, x20, x22 __LF                 \
        mul     x22, x1, x12 __LF                  \
        adcs    x21, x21, x22 __LF                 \
        mul     x22, x11, x12 __LF                 \
        adcs    x8, x8, x22 __LF                   \
        adc     x22, xzr, xzr __LF                 \
        mul     x23, x3, x13 __LF                  \
        mul     x7, x3, x7 __LF                    \
        umulh   x24, x3, x12 __LF                  \
        adds    x17, x17, x24 __LF                 \
        umulh   x24, x4, x12 __LF                  \
        adcs    x19, x19, x24 __LF                 \
        umulh   x24, x5, x12 __LF                  \
        adcs    x20, x20, x24 __LF                 \
        umulh   x24, x6, x12 __LF                  \
        adcs    x21, x21, x24 __LF                 \
        umulh   x24, x1, x12 __LF                  \
        adcs    x8, x8, x24 __LF                   \
        umulh   x12, x11, x12 __LF                 \
        adc     x12, x22, x12 __LF                 \
        adds    x17, x17, x23 __LF                 \
        mul     x22, x4, x13 __LF                  \
        adcs    x19, x19, x22 __LF                 \
        mul     x22, x5, x13 __LF                  \
        adcs    x20, x20, x22 __LF                 \
        mul     x22, x6, x13 __LF                  \
        adcs    x21, x21, x22 __LF                 \
        mul     x22, x1, x13 __LF                  \
        adcs    x8, x8, x22 __LF                   \
        mul     x22, x11, x13 __LF                 \
        adcs    x12, x12, x22 __LF                 \
        adc     x22, xzr, xzr __LF                 \
        umulh   x23, x3, x13 __LF                  \
        adds    x19, x19, x23 __LF                 \
        umulh   x23, x4, x13 __LF                  \
        adcs    x20, x20, x23 __LF                 \
        umulh   x23, x5, x13 __LF                  \
        adcs    x21, x21, x23 __LF                 \
        umulh   x23, x6, x13 __LF                  \
        adcs    x8, x8, x23 __LF                   \
        umulh   x23, x1, x13 __LF                  \
        adcs    x12, x12, x23 __LF                 \
        umulh   x13, x11, x13 __LF                 \
        adc     x13, x22, x13 __LF                 \
        mul     x22, x3, x2 __LF                   \
        adds    x19, x19, x22 __LF                 \
        mul     x22, x4, x2 __LF                   \
        adcs    x20, x20, x22 __LF                 \
        mul     x22, x5, x2 __LF                   \
        adcs    x21, x21, x22 __LF                 \
        mul     x22, x6, x2 __LF                   \
        adcs    x8, x8, x22 __LF                   \
        mul     x22, x1, x2 __LF                   \
        adcs    x12, x12, x22 __LF                 \
        mul     x22, x11, x2 __LF                  \
        adcs    x13, x13, x22 __LF                 \
        adc     x22, xzr, xzr __LF                 \
        umulh   x23, x3, x2 __LF                   \
        adds    x20, x20, x23 __LF                 \
        umulh   x23, x4, x2 __LF                   \
        adcs    x21, x21, x23 __LF                 \
        umulh   x23, x5, x2 __LF                   \
        adcs    x8, x8, x23 __LF                   \
        umulh   x23, x6, x2 __LF                   \
        adcs    x12, x12, x23 __LF                 \
        umulh   x23, x1, x2 __LF                   \
        adcs    x13, x13, x23 __LF                 \
        umulh   x2, x11, x2 __LF                   \
        adc     x2, x22, x2 __LF                   \
        mul     x22, x3, x14 __LF                  \
        umulh   x3, x3, x14 __LF                   \
        adds    x20, x20, x22 __LF                 \
        mul     x22, x4, x14 __LF                  \
        adcs    x21, x21, x22 __LF                 \
        mul     x22, x5, x14 __LF                  \
        adcs    x8, x8, x22 __LF                   \
        mul     x22, x6, x14 __LF                  \
        adcs    x12, x12, x22 __LF                 \
        mul     x22, x1, x14 __LF                  \
        adcs    x13, x13, x22 __LF                 \
        mul     x22, x11, x14 __LF                 \
        adcs    x2, x2, x22 __LF                   \
        adc     x22, xzr, xzr __LF                 \
        umulh   x4, x4, x14 __LF                   \
        adds    x3, x21, x3 __LF                   \
        adcs    x4, x8, x4 __LF                    \
        umulh   x5, x5, x14 __LF                   \
        adcs    x5, x12, x5 __LF                   \
        umulh   x6, x6, x14 __LF                   \
        adcs    x6, x13, x6 __LF                   \
        umulh   x1, x1, x14 __LF                   \
        adcs    x1, x2, x1 __LF                    \
        umulh   x2, x11, x14 __LF                  \
        adc     x2, x22, x2 __LF                   \
        adds    x7, x7, x3 __LF                    \
        adcs    x8, x15, x4 __LF                   \
        adcs    x11, x16, x5 __LF                  \
        adcs    x12, x17, x6 __LF                  \
        adcs    x13, x19, x1 __LF                  \
        adcs    x14, x20, x2 __LF                  \
        adc     x15, x10, xzr __LF                 \
        lsl     x16, x3, #32 __LF                  \
        extr    x17, x4, x3, #32 __LF              \
        adds    x3, x17, x3 __LF                   \
        extr    x19, x5, x4, #32 __LF              \
        adcs    x4, x19, x4 __LF                   \
        extr    x20, x6, x5, #32 __LF              \
        adcs    x5, x20, x5 __LF                   \
        extr    x21, x1, x6, #32 __LF              \
        adcs    x6, x21, x6 __LF                   \
        extr    x22, x2, x1, #32 __LF              \
        adcs    x1, x22, x1 __LF                   \
        lsr     x23, x2, #32 __LF                  \
        adcs    x2, x23, x2 __LF                   \
        adc     x24, xzr, xzr __LF                 \
        adds    x8, x8, x16 __LF                   \
        adcs    x3, x11, x3 __LF                   \
        adcs    x4, x12, x4 __LF                   \
        adcs    x5, x13, x5 __LF                   \
        adcs    x6, x14, x6 __LF                   \
        adcs    x1, x15, x1 __LF                   \
        adcs    x2, x2, xzr __LF                   \
        adc     x11, x24, xzr __LF                 \
        subs    x7, x7, x16 __LF                   \
        sbcs    x8, x8, x17 __LF                   \
        sbcs    x3, x3, x19 __LF                   \
        sbcs    x4, x4, x20 __LF                   \
        sbcs    x5, x5, x21 __LF                   \
        sbcs    x6, x6, x22 __LF                   \
        sbcs    x1, x1, x23 __LF                   \
        sbcs    x2, x2, xzr __LF                   \
        sbc     x11, x11, xzr __LF                 \
        lsl     x12, x1, #32 __LF                  \
        extr    x13, x2, x1, #32 __LF              \
        adds    x14, x2, x12 __LF                  \
        adcs    x15, x1, x13 __LF                  \
        extr    x16, x11, x2, #32 __LF             \
        adcs    x2, x2, x16 __LF                   \
        adc     x17, x11, xzr __LF                 \
        subs    x1, x1, x12 __LF                   \
        sbcs    x12, x14, x13 __LF                 \
        sub     x11, x16, x11 __LF                 \
        sbcs    x11, x15, x11 __LF                 \
        sbcs    x2, x2, xzr __LF                   \
        sbc     x13, x17, xzr __LF                 \
        adds    x1, x7, x1 __LF                    \
        adcs    x7, x8, x12 __LF                   \
        adcs    x3, x3, x11 __LF                   \
        adcs    x2, x4, x2 __LF                    \
        adcs    x4, x5, x13 __LF                   \
        adcs    x5, x6, xzr __LF                   \
        csetm   x8, cc __LF                        \
        and     x9, x8, #0x00000000ffffffff __LF   \
        and     x10, x8, #0xffffffff00000000 __LF  \
        and     x11, x8, #0xfffffffffffffffe __LF  \
        adds    x1, x1, x9 __LF                    \
        adcs    x6, x7, x10 __LF                   \
        adcs    x3, x3, x11 __LF                   \
        adcs    x2, x2, x8 __LF                    \
        adcs    x4, x4, x8 __LF                    \
        adc     x5, x5, x8 __LF                    \
        stp     x1, x6, [P0] __LF                  \
        stp     x3, x2, [P0+16] __LF               \
        stp     x4, x5, [P0+32]

// Corresponds exactly to bignum_sqr_p384_alt

#define sqr_p384(P0,P1)                         \
        ldp     x3, x4, [P1] __LF                  \
        ldp     x5, x6, [P1+16] __LF               \
        ldp     x1, x7, [P1+32] __LF               \
        mov     x9, #1 __LF                        \
        mul     x10, x3, x5 __LF                   \
        umulh   x11, x3, x4 __LF                   \
        mul     x12, x3, x6 __LF                   \
        umulh   x13, x3, x5 __LF                   \
        mul     x14, x3, x1 __LF                   \
        umulh   x15, x3, x6 __LF                   \
        umulh   x16, x3, x1 __LF                   \
        mul     x17, x4, x5 __LF                   \
        adds    x10, x10, x11 __LF                 \
        adcs    x11, x12, x13 __LF                 \
        adcs    x12, x14, x15 __LF                 \
        mul     x13, x3, x7 __LF                   \
        adcs    x13, x13, x16 __LF                 \
        umulh   x14, x3, x7 __LF                   \
        adc     x14, x14, xzr __LF                 \
        mul     x15, x4, x6 __LF                   \
        umulh   x16, x4, x5 __LF                   \
        adds    x11, x11, x17 __LF                 \
        adcs    x12, x12, x15 __LF                 \
        mul     x15, x4, x1 __LF                   \
        adcs    x13, x13, x15 __LF                 \
        mul     x15, x4, x7 __LF                   \
        adcs    x14, x14, x15 __LF                 \
        adc     x15, xzr, xzr __LF                 \
        umulh   x17, x4, x6 __LF                   \
        umulh   x19, x4, x1 __LF                   \
        umulh   x20, x4, x7 __LF                   \
        mul     x21, x5, x6 __LF                   \
        adds    x12, x12, x16 __LF                 \
        adcs    x13, x13, x17 __LF                 \
        adcs    x14, x14, x19 __LF                 \
        adc     x15, x15, x20 __LF                 \
        mul     x16, x5, x1 __LF                   \
        umulh   x17, x5, x6 __LF                   \
        mul     x19, x3, x4 __LF                   \
        mul     x20, x5, x7 __LF                   \
        adds    x13, x13, x21 __LF                 \
        adcs    x14, x14, x16 __LF                 \
        adcs    x15, x15, x20 __LF                 \
        adc     x16, xzr, xzr __LF                 \
        umulh   x20, x5, x1 __LF                   \
        umulh   x21, x3, x3 __LF                   \
        umulh   x22, x5, x7 __LF                   \
        mul     x23, x6, x1 __LF                   \
        adds    x14, x14, x17 __LF                 \
        adcs    x15, x15, x20 __LF                 \
        adc     x16, x16, x22 __LF                 \
        mul     x17, x4, x4 __LF                   \
        umulh   x4, x4, x4 __LF                    \
        adds    x15, x15, x23 __LF                 \
        mul     x20, x6, x7 __LF                   \
        adcs    x16, x16, x20 __LF                 \
        adc     x20, xzr, xzr __LF                 \
        umulh   x22, x6, x1 __LF                   \
        adds    x16, x16, x22 __LF                 \
        umulh   x22, x6, x7 __LF                   \
        adc     x20, x20, x22 __LF                 \
        mul     x22, x1, x7 __LF                   \
        adds    x20, x20, x22 __LF                 \
        adc     x22, xzr, xzr __LF                 \
        adds    x19, x19, x19 __LF                 \
        adcs    x10, x10, x10 __LF                 \
        adcs    x11, x11, x11 __LF                 \
        adcs    x12, x12, x12 __LF                 \
        adcs    x13, x13, x13 __LF                 \
        adcs    x14, x14, x14 __LF                 \
        adcs    x15, x15, x15 __LF                 \
        adcs    x16, x16, x16 __LF                 \
        adcs    x20, x20, x20 __LF                 \
        umulh   x23, x1, x7 __LF                   \
        add     x22, x22, x23 __LF                 \
        adcs    x22, x22, x22 __LF                 \
        adc     x23, xzr, xzr __LF                 \
        adds    x19, x19, x21 __LF                 \
        adcs    x10, x10, x17 __LF                 \
        adcs    x4, x11, x4 __LF                   \
        mul     x11, x5, x5 __LF                   \
        adcs    x11, x12, x11 __LF                 \
        umulh   x5, x5, x5 __LF                    \
        adcs    x5, x13, x5 __LF                   \
        mul     x12, x6, x6 __LF                   \
        adcs    x12, x14, x12 __LF                 \
        umulh   x6, x6, x6 __LF                    \
        adcs    x6, x15, x6 __LF                   \
        mul     x13, x1, x1 __LF                   \
        adcs    x13, x16, x13 __LF                 \
        umulh   x1, x1, x1 __LF                    \
        adcs    x1, x20, x1 __LF                   \
        mul     x14, x7, x7 __LF                   \
        adcs    x14, x22, x14 __LF                 \
        umulh   x7, x7, x7 __LF                    \
        adc     x7, x23, x7 __LF                   \
        mul     x3, x3, x3 __LF                    \
        lsl     x15, x12, #32 __LF                 \
        extr    x16, x6, x12, #32 __LF             \
        extr    x17, x13, x6, #32 __LF             \
        adds    x3, x3, x12 __LF                   \
        adcs    x19, x19, x6 __LF                  \
        adcs    x10, x10, x13 __LF                 \
        adcs    x4, x4, x1 __LF                    \
        adcs    x11, x11, x14 __LF                 \
        adcs    x5, x5, x7 __LF                    \
        adc     x20, x9, xzr __LF                  \
        subs    x3, x3, x15 __LF                   \
        sbcs    x19, x19, x16 __LF                 \
        sbcs    x10, x10, x17 __LF                 \
        extr    x21, x1, x13, #32 __LF             \
        sbcs    x4, x4, x21 __LF                   \
        extr    x22, x14, x1, #32 __LF             \
        sbcs    x11, x11, x22 __LF                 \
        extr    x23, x7, x14, #32 __LF             \
        sbcs    x5, x5, x23 __LF                   \
        lsr     x24, x7, #32 __LF                  \
        sbcs    x20, x20, x24 __LF                 \
        sbc     x25, xzr, xzr __LF                 \
        adds    x12, x16, x12 __LF                 \
        adcs    x6, x17, x6 __LF                   \
        adcs    x13, x21, x13 __LF                 \
        adcs    x1, x22, x1 __LF                   \
        adcs    x14, x23, x14 __LF                 \
        adcs    x7, x24, x7 __LF                   \
        adc     x16, xzr, xzr __LF                 \
        adds    x15, x19, x15 __LF                 \
        adcs    x10, x10, x12 __LF                 \
        adcs    x4, x4, x6 __LF                    \
        adcs    x6, x11, x13 __LF                  \
        adcs    x1, x5, x1 __LF                    \
        adcs    x5, x20, x14 __LF                  \
        adcs    x7, x25, x7 __LF                   \
        adc     x11, x25, x16 __LF                 \
        lsl     x12, x5, #32 __LF                  \
        extr    x13, x7, x5, #32 __LF              \
        adds    x14, x7, x12 __LF                  \
        adcs    x16, x5, x13 __LF                  \
        extr    x17, x11, x7, #32 __LF             \
        adcs    x7, x7, x17 __LF                   \
        adc     x19, x11, xzr __LF                 \
        subs    x5, x5, x12 __LF                   \
        sbcs    x12, x14, x13 __LF                 \
        sub     x11, x17, x11 __LF                 \
        sbcs    x11, x16, x11 __LF                 \
        sbcs    x7, x7, xzr __LF                   \
        sbc     x13, x19, xzr __LF                 \
        adds    x3, x3, x5 __LF                    \
        adcs    x5, x15, x12 __LF                  \
        adcs    x10, x10, x11 __LF                 \
        adcs    x4, x4, x7 __LF                    \
        adcs    x6, x6, x13 __LF                   \
        adcs    x1, x1, xzr __LF                   \
        csetm   x8, cc __LF                        \
        and     x9, x8, #0x00000000ffffffff __LF   \
        and     x11, x8, #0xffffffff00000000 __LF  \
        and     x12, x8, #0xfffffffffffffffe __LF  \
        adds    x3, x3, x9 __LF                    \
        adcs    x5, x5, x11 __LF                   \
        adcs    x7, x10, x12 __LF                  \
        adcs    x4, x4, x8 __LF                    \
        adcs    x6, x6, x8 __LF                    \
        adc     x1, x1, x8 __LF                    \
        stp     x3, x5, [P0] __LF                  \
        stp     x7, x4, [P0+16] __LF               \
        stp     x6, x1, [P0+32]

// Corresponds exactly to bignum_sub_p384

#define sub_p384(P0,P1,P2)                      \
        ldp     x5, x6, [P1] __LF                  \
        ldp     x4, x3, [P2] __LF                  \
        subs    x5, x5, x4 __LF                    \
        sbcs    x6, x6, x3 __LF                    \
        ldp     x7, x8, [P1+16] __LF               \
        ldp     x4, x3, [P2+16] __LF               \
        sbcs    x7, x7, x4 __LF                    \
        sbcs    x8, x8, x3 __LF                    \
        ldp     x9, x10, [P1+32] __LF              \
        ldp     x4, x3, [P2+32] __LF               \
        sbcs    x9, x9, x4 __LF                    \
        sbcs    x10, x10, x3 __LF                  \
        csetm   x3, lo __LF                        \
        mov     x4, #4294967295 __LF               \
        and     x4, x4, x3 __LF                    \
        adds    x5, x5, x4 __LF                    \
        eor     x4, x4, x3 __LF                    \
        adcs    x6, x6, x4 __LF                    \
        mov     x4, #-2 __LF                       \
        and     x4, x4, x3 __LF                    \
        adcs    x7, x7, x4 __LF                    \
        adcs    x8, x8, x3 __LF                    \
        adcs    x9, x9, x3 __LF                    \
        adc     x10, x10, x3 __LF                  \
        stp     x5, x6, [P0] __LF                  \
        stp     x7, x8, [P0+16] __LF               \
        stp     x9, x10, [P0+32]

S2N_BN_SYMBOL(p384_jadd_alt):
        CFI_START

// Save regs and make room on stack for temporary variables. The field
// operations use x1-x17 and x19-x25, and the input pointers are kept in
// x26 and x27 and the output pointer in x0, none of which they modify.
// The frame offsets are written as numerals (NSPACE = 336 here)
// because the AWS-LC FIPS delocator rejects composite expressions.

        CFI_DEC_SP(416)
        CFI_STACKSAVE2X(x19,x20,336,344)
        CFI_STACKSAVE2X(x21,x22,352,360)
        CFI_STACKSAVE2X(x23,x24,368,376)
        CFI_STACKSAVE2X(x25,x26,384,392)
        CFI_STACKSAVE1Z(x27,400)

// Move the input arguments to stable places

        mov     input_x, x1
        mov     input_y, x2

// Main code, just a sequence of basic field operations
// 12 * multiply + 4 * square + 7 * subtract

        sqr_p384(z1sq,z_1)
        sqr_p384(z2sq,z_2)

        mul_p384(y1a,z_2,y_1)
        mul_p384(y2a,z_1,y_2)

        mul_p384(x2a,z1sq,x_2)
        mul_p384(x1a,z2sq,x_1)
        mul_p384(y2a,z1sq,y2a)
        mul_p384(y1a,z2sq,y1a)

        sub_p384(xd,x2a,x1a)
        sub_p384(yd,y2a,y1a)

        sqr_p384(zz,xd)
        sqr_p384(ww,yd)

        mul_p384(zzx1,zz,x1a)
        mul_p384(zzx2,zz,x2a)

        sub_p384(resx,ww,zzx1)
        sub_p384(t1,zzx2,zzx1)

        mul_p384(xd,xd,z_1)

        sub_p384(resx,resx,zzx2)

        sub_p384(t2,zzx1,resx)

        mul_p384(t1,t1,y1a)
        mul_p384(resz,xd,z_2)
        mul_p384(t2,yd,t2)

        sub_p384(resy,t2,t1)

// Load in the z coordinates of the inputs to check for P1 = 0 and P2 = 0
// The condition codes get set by a comparison (P2 != 0) - (P1 != 0)
// So  "HI" <=> CF /\ ~ZF <=> P1 = 0 /\ ~(P2 = 0)
// and "LO" <=> ~CF       <=> ~(P1 = 0) /\ P2 = 0

        ldp     x24, x1, [z_1]
        ldp     x2, x3, [z_1+16]
        ldp     x4, x5, [z_1+32]

        orr     x20, x24, x1
        orr     x21, x2, x3
        orr     x22, x4, x5
        orr     x20, x20, x21
        orr     x20, x20, x22
        cmp     x20, xzr
        cset    x20, ne

        ldp     x6, x7, [z_2]
        ldp     x8, x9, [z_2+16]
        ldp     x10, x11, [z_2+32]

        orr     x21, x6, x7
        orr     x22, x8, x9
        orr     x23, x10, x11
        orr     x21, x21, x22
        orr     x21, x21, x23
        cmp     x21, xzr
        cset    x21, ne

        cmp     x21, x20

// Multiplex the outputs accordingly, re-using the z's in registers

        ldp     x12, x13, [resz]
        csel    x12, x24, x12, lo
        csel    x13, x1, x13, lo
        csel    x12, x6, x12, hi
        csel    x13, x7, x13, hi
        ldp     x14, x15, [resz+16]
        csel    x14, x2, x14, lo
        csel    x15, x3, x15, lo
        csel    x14, x8, x14, hi
        csel    x15, x9, x15, hi
        ldp     x16, x17, [resz+32]
        csel    x16, x4, x16, lo
        csel    x17, x5, x17, lo
        csel    x16, x10, x16, hi
        csel    x17, x11, x17, hi

        ldp     x20, x21, [x_1]
        ldp     x24, x1, [resx]
        csel    x24, x20, x24, lo
        csel    x1, x21, x1, lo
        ldp     x20, x21, [x_2]
        csel    x24, x20, x24, hi
        csel    x1, x21, x1, hi

        ldp     x20, x21, [x_1+16]
        ldp     x2, x3, [resx+16]
        csel    x2, x20, x2, lo
        csel    x3, x21, x3, lo
        ldp     x20, x21, [x_2+16]
        csel    x2, x20, x2, hi
        csel    x3, x21, x3, hi

        ldp     x20, x21, [x_1+32]
        ldp     x4, x5, [resx+32]
        csel    x4, x20, x4, lo
        csel    x5, x21, x5, lo
        ldp     x20, x21, [x_2+32]
        csel    x4, x20, x4, hi
        csel    x5, x21, x5, hi

        ldp     x20, x21, [y_1]
        ldp     x6, x7, [resy]
        csel    x6, x20, x6, lo
        csel    x7, x21, x7, lo
        ldp     x20, x21, [y_2]
        csel    x6, x20, x6, hi
        csel    x7, x21, x7, hi

        ldp     x20, x21, [y_1+16]
        ldp     x8, x9, [resy+16]
        csel    x8, x20, x8, lo
        csel    x9, x21, x9, lo
        ldp     x20, x21, [y_2+16]
        csel    x8, x20, x8, hi
        csel    x9, x21, x9, hi

        ldp     x20, x21, [y_1+32]
        ldp     x10, x11, [resy+32]
        csel    x10, x20, x10, lo
        csel    x11, x21, x11, lo
        ldp     x20, x21, [y_2+32]
        csel    x10, x20, x10, hi
        csel    x11, x21, x11, hi

// Finally store back the multiplexed values

        stp     x24, x1, [x_3]
        stp     x2, x3, [x_3+16]
        stp     x4, x5, [x_3+32]
        stp     x6, x7, [y_3]
        stp     x8, x9, [y_3+16]
        stp     x10, x11, [y_3+32]
        stp     x12, x13, [z_3]
        stp     x14, x15, [z_3+16]
        stp     x16, x17, [z_3+32]

// Restore stack and registers

        CFI_STACKLOAD2(x19,x20,336)
        CFI_STACKLOAD2(x21,x22,352)
        CFI_STACKLOAD2(x23,x24,368)
        CFI_STACKLOAD2(x25,x26,384)
        CFI_STACKLOAD1Z(x27,400)
        CFI_INC_SP(416)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jadd_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
