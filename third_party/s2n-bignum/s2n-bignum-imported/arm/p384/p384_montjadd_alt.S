// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point addition on NIST curve P-384 in Montgomery-Jacobian coordinates
//
//    extern void p384_montjadd_alt(uint64_t p3[static 18],
//                                  const uint64_t p1[static 18],
//                                  const uint64_t p2[static 18]);
//
// Does p3 := p1 + p2 where all points are regarded as Jacobian triples with
// each coordinate in the Montgomery domain, i.e. x' = (2^384 * x) mod p_384.
// A Jacobian triple (x',y',z') represents affine point (x/z^2,y/z^3).
//
// Standard ARM ABI: X0 = p3, X1 = p1, X2 = p2
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjadd_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjadd_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjadd_alt)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48

// Stable homes for input arguments during main code sequence

#define input_z x0
#define input_x x29
#define input_y x30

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

// Corresponds exactly to bignum_montmul_p384_alt

#define montmul_p384(P0,P1,P2)                  \
        ldp     x3, x4, [P1] __LF                  \
        ldr     x5, [P2] __LF                      \
        ldr     x6, [P2+8] __LF                    \
        mov     x7, #0xffffffff __LF               \
        mov     x8, #1 __LF                        \
        ldp     x9, x10, [P1+16] __LF              \
        ldp     x1, x11, [P1+32] __LF              \
        ldr     x12, [P2+16] __LF                  \
        ldr     x13, [P2+24] __LF                  \
        ldr     x14, [P2+32] __LF                  \
        ldr     x2, [P2+40] __LF                   \
        mul     x15, x3, x5 __LF                   \
        umulh   x16, x3, x5 __LF                   \
        mul     x17, x4, x5 __LF                   \
        umulh   x19, x4, x5 __LF                   \
        mul     x20, x9, x5 __LF                   \
        lsl     x21, x15, #32 __LF                 \
        mul     x22, x3, x6 __LF                   \
        umulh   x23, x9, x5 __LF                   \
        mul     x24, x4, x6 __LF                   \
        adds    x16, x17, x16 __LF                 \
        adcs    x17, x20, x19 __LF                 \
        mul     x19, x10, x5 __LF                  \
        adcs    x19, x19, x23 __LF                 \
        mul     x20, x1, x5 __LF                   \
        umulh   x23, x10, x5 __LF                  \
        adcs    x20, x20, x23 __LF                 \
        mul     x23, x11, x5 __LF                  \
        umulh   x25, x1, x5 __LF                   \
        adcs    x23, x23, x25 __LF                 \
        umulh   x5, x11, x5 __LF                   \
        adc     x5, x5, xzr __LF                   \
        adds    x15, x15, x21 __LF                 \
        lsr     x25, x15, #32 __LF                 \
        cinc    x26, x25, cs __LF                  \
        umulh   x27, x3, x6 __LF                   \
        sub     x28, x16, x21 __LF                 \
        subs    x21, x21, x26 __LF                 \
        sbc     x25, x25, xzr __LF                 \
        add     x26, x28, x26 __LF                 \
        adds    x25, x25, x15 __LF                 \
        adc     x28, xzr, xzr __LF                 \
        cmp     x16, x21 __LF                      \
        sbcs    x16, x17, x25 __LF                 \
        sbcs    x17, x19, x28 __LF                 \
        cset    x19, lo __LF                       \
        adds    x21, x26, x22 __LF                 \
        adcs    x16, x16, x24 __LF                 \
        mul     x22, x9, x6 __LF                   \
        adcs    x17, x17, x22 __LF                 \
        mul     x22, x10, x6 __LF                  \
        adcs    x20, x20, x22 __LF                 \
        mul     x22, x1, x6 __LF                   \
        adcs    x22, x23, x22 __LF                 \
        mul     x23, x11, x6 __LF                  \
        adcs    x5, x5, x23 __LF                   \
        adc     x23, xzr, xzr __LF                 \
        umulh   x24, x4, x6 __LF                   \
        mul     x25, x3, x12 __LF                  \
        adds    x16, x16, x27 __LF                 \
        adcs    x17, x17, x24 __LF                 \
        umulh   x24, x9, x6 __LF                   \
        adcs    x20, x20, x24 __LF                 \
        umulh   x24, x10, x6 __LF                  \
        adcs    x22, x22, x24 __LF                 \
        umulh   x24, x1, x6 __LF                   \
        adcs    x5, x5, x24 __LF                   \
        umulh   x6, x11, x6 __LF                   \
        adc     x6, x23, x6 __LF                   \
        mul     x23, x4, x12 __LF                  \
        lsl     x24, x21, #32 __LF                 \
        adds    x21, x21, x24 __LF                 \
        lsr     x26, x21, #32 __LF                 \
        cinc    x27, x26, cs __LF                  \
        sub     x28, x16, x24 __LF                 \
        subs    x24, x24, x27 __LF                 \
        sbc     x26, x26, xzr __LF                 \
        add     x27, x28, x27 __LF                 \
        adds    x26, x26, x21 __LF                 \
        adc     x19, x19, xzr __LF                 \
        cmp     x16, x24 __LF                      \
        sbcs    x16, x17, x26 __LF                 \
        sbcs    x17, x20, x19 __LF                 \
        cset    x19, lo __LF                       \
        adds    x20, x27, x25 __LF                 \
        adcs    x16, x16, x23 __LF                 \
        mul     x23, x9, x12 __LF                  \
        adcs    x17, x17, x23 __LF                 \
        mul     x23, x10, x12 __LF                 \
        adcs    x22, x22, x23 __LF                 \
        mul     x23, x1, x12 __LF                  \
        adcs    x5, x5, x23 __LF                   \
        mul     x23, x11, x12 __LF                 \
        adcs    x6, x6, x23 __LF                   \
        adc     x23, xzr, xzr __LF                 \
        lsl     x24, x20, #32 __LF                 \
        adds    x20, x20, x24 __LF                 \
        lsr     x25, x20, #32 __LF                 \
        cinc    x26, x25, cs __LF                  \
        umulh   x27, x3, x12 __LF                  \
        adds    x16, x16, x27 __LF                 \
        umulh   x27, x4, x12 __LF                  \
        adcs    x17, x17, x27 __LF                 \
        umulh   x27, x9, x12 __LF                  \
        adcs    x22, x22, x27 __LF                 \
        umulh   x27, x10, x12 __LF                 \
        adcs    x5, x5, x27 __LF                   \
        umulh   x27, x1, x12 __LF                  \
        adcs    x6, x6, x27 __LF                   \
        umulh   x12, x11, x12 __LF                 \
        adc     x12, x23, x12 __LF                 \
        sub     x23, x16, x24 __LF                 \
        subs    x24, x24, x26 __LF                 \
        sbc     x25, x25, xzr __LF                 \
        add     x23, x23, x26 __LF                 \
        adds    x25, x25, x20 __LF                 \
        adc     x19, x19, xzr __LF                 \
        cmp     x16, x24 __LF                      \
        sbcs    x16, x17, x25 __LF                 \
        sbcs    x17, x22, x19 __LF                 \
        cset    x19, lo __LF                       \
        mul     x22, x3, x13 __LF                  \
        adds    x22, x23, x22 __LF                 \
        mul     x23, x4, x13 __LF                  \
        adcs    x16, x16, x23 __LF                 \
        mul     x23, x9, x13 __LF                  \
        adcs    x17, x17, x23 __LF                 \
        mul     x23, x10, x13 __LF                 \
        adcs    x5, x5, x23 __LF                   \
        mul     x23, x1, x13 __LF                  \
        adcs    x6, x6, x23 __LF                   \
        mul     x23, x11, x13 __LF                 \
        adcs    x12, x12, x23 __LF                 \
        adc     x23, xzr, xzr __LF                 \
        mul     x24, x3, x14 __LF                  \
        umulh   x25, x3, x13 __LF                  \
        adds    x16, x16, x25 __LF                 \
        umulh   x25, x4, x13 __LF                  \
        adcs    x17, x17, x25 __LF                 \
        umulh   x25, x9, x13 __LF                  \
        adcs    x5, x5, x25 __LF                   \
        umulh   x25, x10, x13 __LF                 \
        adcs    x6, x6, x25 __LF                   \
        umulh   x25, x1, x13 __LF                  \
        adcs    x12, x12, x25 __LF                 \
        umulh   x13, x11, x13 __LF                 \
        adc     x13, x23, x13 __LF                 \
        lsl     x23, x22, #32 __LF                 \
        adds    x22, x22, x23 __LF                 \
        lsr     x25, x22, #32 __LF                 \
        cinc    x26, x25, cs __LF                  \
        sub     x27, x16, x23 __LF                 \
        subs    x23, x23, x26 __LF                 \
        sbc     x25, x25, xzr __LF                 \
        add     x26, x27, x26 __LF                 \
        adds    x25, x25, x22 __LF                 \
        adc     x19, x19, xzr __LF                 \
        cmp     x16, x23 __LF                      \
        sbcs    x16, x17, x25 __LF                 \
        sbcs    x5, x5, x19 __LF                   \
        cset    x17, lo __LF                       \
        adds    x19, x26, x24 __LF                 \
        mul     x23, x4, x14 __LF                  \
        adcs    x16, x16, x23 __LF                 \
        mul     x23, x9, x14 __LF                  \
        adcs    x5, x5, x23 __LF                   \
        mul     x23, x10, x14 __LF                 \
        adcs    x6, x6, x23 __LF                   \
        mul     x23, x1, x14 __LF                  \
        adcs    x12, x12, x23 __LF                 \
        mul     x23, x11, x14 __LF                 \
        adcs    x13, x13, x23 __LF                 \
        adc     x23, xzr, xzr __LF                 \
        lsl     x24, x19, #32 __LF                 \
        adds    x19, x19, x24 __LF                 \
        lsr     x25, x19, #32 __LF                 \
        cinc    x26, x25, cs __LF                  \
        mul     x27, x3, x2 __LF                   \
        umulh   x28, x3, x14 __LF                  \
        umulh   x3, x3, x2 __LF                    \
        adds    x16, x16, x28 __LF                 \
        umulh   x28, x4, x14 __LF                  \
        adcs    x5, x5, x28 __LF                   \
        umulh   x28, x9, x14 __LF                  \
        adcs    x6, x6, x28 __LF                   \
        umulh   x28, x10, x14 __LF                 \
        adcs    x12, x12, x28 __LF                 \
        umulh   x28, x1, x14 __LF                  \
        adcs    x13, x13, x28 __LF                 \
        umulh   x14, x11, x14 __LF                 \
        adc     x14, x23, x14 __LF                 \
        sub     x23, x16, x24 __LF                 \
        subs    x24, x24, x26 __LF                 \
        sbc     x25, x25, xzr __LF                 \
        add     x23, x23, x26 __LF                 \
        adds    x25, x25, x19 __LF                 \
        adc     x17, x17, xzr __LF                 \
        cmp     x16, x24 __LF                      \
        sbcs    x5, x5, x25 __LF                   \
        sbcs    x6, x6, x17 __LF                   \
        cset    x16, lo __LF                       \
        adds    x17, x23, x27 __LF                 \
        mul     x23, x4, x2 __LF                   \
        adcs    x5, x5, x23 __LF                   \
        mul     x23, x9, x2 __LF                   \
        adcs    x6, x6, x23 __LF                   \
        mul     x23, x10, x2 __LF                  \
        adcs    x12, x12, x23 __LF                 \
        mul     x23, x1, x2 __LF                   \
        adcs    x13, x13, x23 __LF                 \
        mul     x23, x11, x2 __LF                  \
        adcs    x14, x14, x23 __LF                 \
        adc     x23, xzr, xzr __LF                 \
        lsl     x24, x17, #32 __LF                 \
        adds    x17, x17, x24 __LF                 \
        lsr     x25, x17, #32 __LF                 \
        cinc    x26, x25, cs __LF                  \
        umulh   x4, x4, x2 __LF                    \
        adds    x3, x5, x3 __LF                    \
        adcs    x4, x6, x4 __LF                    \
        umulh   x5, x9, x2 __LF                    \
        adcs    x5, x12, x5 __LF                   \
        umulh   x6, x10, x2 __LF                   \
        adcs    x6, x13, x6 __LF                   \
        umulh   x1, x1, x2 __LF                    \
        adcs    x1, x14, x1 __LF                   \
        umulh   x2, x11, x2 __LF                   \
        adc     x2, x23, x2 __LF                   \
        sub     x9, x3, x24 __LF                   \
        subs    x10, x24, x26 __LF                 \
        sbc     x11, x25, xzr __LF                 \
        add     x9, x9, x26 __LF                   \
        adds    x11, x11, x17 __LF                 \
        adc     x12, x16, xzr __LF                 \
        cmp     x3, x10 __LF                       \
        sbcs    x3, x4, x11 __LF                   \
        sbcs    x4, x5, x12 __LF                   \
        sbcs    x5, x6, xzr __LF                   \
        sbcs    x1, x1, xzr __LF                   \
        sbcs    x2, x2, xzr __LF                   \
        sbc     x6, xzr, xzr __LF                  \
        adds    x9, x9, x15 __LF                   \
        adcs    x3, x3, x21 __LF                   \
        adcs    x4, x4, x20 __LF                   \
        adcs    x5, x5, x22 __LF                   \
        adcs    x1, x1, x19 __LF                   \
        adcs    x2, x2, x17 __LF                   \
        adc     x6, x6, xzr __LF                   \
        subs    x10, x9, x7 __LF                   \
        adcs    x7, x3, x7 __LF                    \
        adcs    x8, x4, x8 __LF                    \
        adcs    x11, x5, xzr __LF                  \
        adcs    x12, x1, xzr __LF                  \
        adcs    x13, x2, xzr __LF                  \
        sbcs    xzr, x6, xzr __LF                  \
        csel    x6, x9, x10, lo __LF               \
        csel    x3, x3, x7, lo __LF                \
        csel    x4, x4, x8, lo __LF                \
        csel    x5, x5, x11, lo __LF               \
        csel    x1, x1, x12, lo __LF               \
        csel    x2, x2, x13, lo __LF               \
        stp     x6, x3, [P0] __LF                  \
        stp     x4, x5, [P0+16] __LF               \
        stp     x1, x2, [P0+32]

// Corresponds exactly to bignum_montsqr_p384_alt

#define montsqr_p384(P0,P1)                     \
        ldp     x3, x4, [P1] __LF                  \
        ldp     x5, x6, [P1+16] __LF               \
        ldp     x1, x7, [P1+32] __LF               \
        mov     x8, #0xffffffff __LF               \
        mov     x9, #1 __LF                        \
        mul     x10, x3, x4 __LF                   \
        mul     x11, x3, x3 __LF                   \
        umulh   x12, x3, x4 __LF                   \
        umulh   x13, x3, x3 __LF                   \
        mul     x14, x3, x5 __LF                   \
        umulh   x15, x3, x5 __LF                   \
        lsl     x16, x11, #32 __LF                 \
        adds    x12, x14, x12 __LF                 \
        mul     x14, x3, x6 __LF                   \
        adcs    x14, x14, x15 __LF                 \
        mul     x15, x3, x1 __LF                   \
        umulh   x17, x3, x6 __LF                   \
        adcs    x15, x15, x17 __LF                 \
        mul     x17, x3, x7 __LF                   \
        umulh   x19, x3, x1 __LF                   \
        adcs    x17, x17, x19 __LF                 \
        umulh   x3, x3, x7 __LF                    \
        adc     x3, x3, xzr __LF                   \
        mul     x19, x4, x5 __LF                   \
        adds    x14, x14, x19 __LF                 \
        mul     x19, x4, x6 __LF                   \
        adcs    x15, x15, x19 __LF                 \
        mul     x19, x4, x1 __LF                   \
        adcs    x17, x17, x19 __LF                 \
        mul     x19, x4, x7 __LF                   \
        adcs    x3, x3, x19 __LF                   \
        adc     x19, xzr, xzr __LF                 \
        umulh   x20, x4, x5 __LF                   \
        adds    x15, x15, x20 __LF                 \
        umulh   x20, x4, x6 __LF                   \
        adcs    x17, x17, x20 __LF                 \
        umulh   x20, x4, x1 __LF                   \
        adcs    x3, x3, x20 __LF                   \
        umulh   x20, x4, x7 __LF                   \
        adc     x19, x19, x20 __LF                 \
        mul     x20, x5, x6 __LF                   \
        adds    x17, x17, x20 __LF                 \
        mul     x20, x5, x1 __LF                   \
        adcs    x3, x3, x20 __LF                   \
        mul     x20, x5, x7 __LF                   \
        adcs    x19, x19, x20 __LF                 \
        adc     x20, xzr, xzr __LF                 \
        umulh   x21, x5, x6 __LF                   \
        adds    x3, x3, x21 __LF                   \
        umulh   x21, x5, x1 __LF                   \
        adcs    x19, x19, x21 __LF                 \
        umulh   x21, x5, x7 __LF                   \
        adc     x20, x20, x21 __LF                 \
        mul     x21, x6, x1 __LF                   \
        adds    x19, x19, x21 __LF                 \
        mul     x21, x6, x7 __LF                   \
        adcs    x20, x20, x21 __LF                 \
        adc     x21, xzr, xzr __LF                 \
        umulh   x22, x6, x1 __LF                   \
        adds    x20, x20, x22 __LF                 \
        umulh   x22, x6, x7 __LF                   \
        adc     x21, x21, x22 __LF                 \
        mul     x22, x1, x7 __LF                   \
        adds    x21, x21, x22 __LF                 \
        adc     x22, xzr, xzr __LF                 \
        adds    x10, x10, x10 __LF                 \
        adcs    x12, x12, x12 __LF                 \
        adcs    x14, x14, x14 __LF                 \
        adcs    x15, x15, x15 __LF                 \
        adcs    x17, x17, x17 __LF                 \
        adcs    x3, x3, x3 __LF                    \
        adcs    x19, x19, x19 __LF                 \
        adcs    x20, x20, x20 __LF                 \
        adcs    x21, x21, x21 __LF                 \
        umulh   x23, x1, x7 __LF                   \
        add     x22, x22, x23 __LF                 \
        adcs    x22, x22, x22 __LF                 \
        adc     x23, xzr, xzr __LF                 \
        mul     x24, x4, x4 __LF                   \
        adds    x11, x11, x16 __LF                 \
        lsr     x25, x11, #32 __LF                 \
        cinc    x26, x25, cs __LF                  \
        umulh   x4, x4, x4 __LF                    \
        adds    x10, x10, x13 __LF                 \
        adcs    x12, x12, x24 __LF                 \
        adcs    x4, x14, x4 __LF                   \
        mul     x13, x5, x5 __LF                   \
        adcs    x13, x15, x13 __LF                 \
        umulh   x5, x5, x5 __LF                    \
        adcs    x5, x17, x5 __LF                   \
        mul     x14, x6, x6 __LF                   \
        adcs    x3, x3, x14 __LF                   \
        umulh   x6, x6, x6 __LF                    \
        adcs    x6, x19, x6 __LF                   \
        mul     x14, x1, x1 __LF                   \
        adcs    x14, x20, x14 __LF                 \
        umulh   x1, x1, x1 __LF                    \
        adcs    x1, x21, x1 __LF                   \
        mul     x15, x7, x7 __LF                   \
        adcs    x15, x22, x15 __LF                 \
        umulh   x7, x7, x7 __LF                    \
        adc     x7, x23, x7 __LF                   \
        sub     x17, x10, x16 __LF                 \
        add     x17, x17, x26 __LF                 \
        subs    x16, x16, x26 __LF                 \
        sbc     x19, x25, xzr __LF                 \
        lsl     x20, x17, #32 __LF                 \
        adds    x19, x19, x11 __LF                 \
        adc     x21, xzr, xzr __LF                 \
        cmp     x10, x16 __LF                      \
        sbcs    x10, x12, x19 __LF                 \
        sbcs    x4, x4, x21 __LF                   \
        cset    x12, lo __LF                       \
        adds    x16, x17, x20 __LF                 \
        lsr     x17, x16, #32 __LF                 \
        cinc    x19, x17, cs __LF                  \
        sub     x21, x10, x20 __LF                 \
        add     x21, x21, x19 __LF                 \
        subs    x19, x20, x19 __LF                 \
        sbc     x17, x17, xzr __LF                 \
        lsl     x20, x21, #32 __LF                 \
        adds    x17, x17, x16 __LF                 \
        adc     x12, x12, xzr __LF                 \
        cmp     x10, x19 __LF                      \
        sbcs    x4, x4, x17 __LF                   \
        sbcs    x10, x13, x12 __LF                 \
        cset    x12, lo __LF                       \
        adds    x13, x21, x20 __LF                 \
        lsr     x17, x13, #32 __LF                 \
        cinc    x19, x17, cs __LF                  \
        sub     x21, x4, x20 __LF                  \
        add     x21, x21, x19 __LF                 \
        subs    x19, x20, x19 __LF                 \
        sbc     x17, x17, xzr __LF                 \
        lsl     x20, x21, #32 __LF                 \
        adds    x17, x17, x13 __LF                 \
        adc     x12, x12, xzr __LF                 \
        cmp     x4, x19 __LF                       \
        sbcs    x4, x10, x17 __LF                  \
        sbcs    x5, x5, x12 __LF                   \
        cset    x10, lo __LF                       \
        adds    x12, x21, x20 __LF                 \
        lsr     x17, x12, #32 __LF                 \
        cinc    x19, x17, cs __LF                  \
        sub     x21, x4, x20 __LF                  \
        add     x21, x21, x19 __LF                 \
        subs    x19, x20, x19 __LF                 \
        sbc     x17, x17, xzr __LF                 \
        lsl     x20, x21, #32 __LF                 \
        adds    x17, x17, x12 __LF                 \
        adc     x10, x10, xzr __LF                 \
        cmp     x4, x19 __LF                       \
        sbcs    x4, x5, x17 __LF                   \
        sbcs    x3, x3, x10 __LF                   \
        cset    x5, lo __LF                        \
        adds    x10, x21, x20 __LF                 \
        lsr     x17, x10, #32 __LF                 \
        cinc    x19, x17, cs __LF                  \
        sub     x21, x4, x20 __LF                  \
        add     x21, x21, x19 __LF                 \
        subs    x19, x20, x19 __LF                 \
        sbc     x17, x17, xzr __LF                 \
        lsl     x20, x21, #32 __LF                 \
        adds    x17, x17, x10 __LF                 \
        adc     x5, x5, xzr __LF                   \
        cmp     x4, x19 __LF                       \
        sbcs    x3, x3, x17 __LF                   \
        sbcs    x4, x6, x5 __LF                    \
        cset    x5, lo __LF                        \
        adds    x6, x21, x20 __LF                  \
        lsr     x17, x6, #32 __LF                  \
        cinc    x19, x17, cs __LF                  \
        sub     x21, x3, x20 __LF                  \
        add     x21, x21, x19 __LF                 \
        subs    x19, x20, x19 __LF                 \
        sbc     x17, x17, xzr __LF                 \
        adds    x17, x17, x6 __LF                  \
        adc     x5, x5, xzr __LF                   \
        cmp     x3, x19 __LF                       \
        sbcs    x3, x4, x17 __LF                   \
        sbcs    x4, x14, x5 __LF                   \
        sbcs    x1, x1, xzr __LF                   \
        sbcs    x5, x15, xzr __LF                  \
        sbcs    x7, x7, xzr __LF                   \
        sbc     x14, xzr, xzr __LF                 \
        adds    x11, x21, x11 __LF                 \
        adcs    x3, x3, x16 __LF                   \
        adcs    x4, x4, x13 __LF                   \
        adcs    x1, x1, x12 __LF                   \
        adcs    x5, x5, x10 __LF                   \
        adcs    x6, x7, x6 __LF                    \
        adc     x7, x14, xzr __LF                  \
        subs    x10, x11, x8 __LF                  \
        adcs    x8, x3, x8 __LF                    \
        adcs    x9, x4, x9 __LF                    \
        adcs    x12, x1, xzr __LF                  \
        adcs    x13, x5, xzr __LF                  \
        adcs    x14, x6, xzr __LF                  \
        sbcs    xzr, x7, xzr __LF                  \
        csel    x7, x11, x10, lo __LF              \
        csel    x3, x3, x8, lo __LF                \
        csel    x4, x4, x9, lo __LF                \
        csel    x1, x1, x12, lo __LF               \
        csel    x5, x5, x13, lo __LF               \
        csel    x6, x6, x14, lo __LF               \
        stp     x7, x3, [P0] __LF                  \
        stp     x4, x1, [P0+16] __LF               \
        stp     x5, x6, [P0+32]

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

S2N_BN_SYMBOL(p384_montjadd_alt):
        CFI_START

// Save regs and make room on stack for temporary variables. All of
// x19-x30 are saved: the field operations use x1-x28, while the input
// pointers are kept in x29 and x30 and the output pointer stays in x0,
// none of which they modify.
// The frame offsets are written as numerals (NSPACE = 336 here)
// because the AWS-LC FIPS delocator rejects composite expressions.

        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,336,344)
        CFI_STACKSAVE2X(x21,x22,352,360)
        CFI_STACKSAVE2X(x23,x24,368,376)
        CFI_STACKSAVE2X(x25,x26,384,392)
        CFI_STACKSAVE2X(x27,x28,400,408)
        CFI_STACKSAVE2X(x29,x30,416,424)

// Move the input arguments to stable places

        mov     input_x, x1
        mov     input_y, x2

// Main code, just a sequence of basic field operations
// 12 * multiply + 4 * square + 7 * subtract

        montsqr_p384(z1sq,z_1)
        montsqr_p384(z2sq,z_2)

        montmul_p384(y1a,z_2,y_1)
        montmul_p384(y2a,z_1,y_2)

        montmul_p384(x2a,z1sq,x_2)
        montmul_p384(x1a,z2sq,x_1)
        montmul_p384(y2a,z1sq,y2a)
        montmul_p384(y1a,z2sq,y1a)

        sub_p384(xd,x2a,x1a)
        sub_p384(yd,y2a,y1a)

        montsqr_p384(zz,xd)
        montsqr_p384(ww,yd)

        montmul_p384(zzx1,zz,x1a)
        montmul_p384(zzx2,zz,x2a)

        sub_p384(resx,ww,zzx1)
        sub_p384(t1,zzx2,zzx1)

        montmul_p384(xd,xd,z_1)

        sub_p384(resx,resx,zzx2)

        sub_p384(t2,zzx1,resx)

        montmul_p384(t1,t1,y1a)
        montmul_p384(resz,xd,z_2)
        montmul_p384(t2,yd,t2)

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
        CFI_STACKLOAD2(x27,x28,400)
        CFI_STACKLOAD2(x29,x30,416)
        CFI_INC_SP(432)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_montjadd_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
