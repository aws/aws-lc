// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point mixed addition on NIST curve P-384 in Jacobian coordinates
//
//    extern void p384_jmixadd(uint64_t p3[static 18],
//                             const uint64_t p1[static 18],
//                             const uint64_t p2[static 12]);
//
// Does p3 := p1 + p2 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
// The "mixed" part means that p2 only has x and y coordinates, with the
// implicit z coordinate assumed to be the identity.
//
// Standard ARM ABI: X0 = p3, X1 = p1, X2 = p2
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jmixadd)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jmixadd)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jmixadd)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48

// Stable homes for input arguments during main code sequence

#define input_z x0
#define input_x x27
#define input_y x28

// Pointer-offset pairs for inputs and outputs

#define x_1 input_x, #0
#define y_1 input_x, #NUMSIZE
#define z_1 input_x, #(2*NUMSIZE)

#define x_2 input_y, #0
#define y_2 input_y, #NUMSIZE

#define x_3 input_z, #0
#define y_3 input_z, #NUMSIZE
#define z_3 input_z, #(2*NUMSIZE)

// Pointer-offset pairs for temporaries, with some aliasing
// #NSPACE is the total stack needed for these temporaries, including
// the scratch space at the bottom used by mul_p384

#define zp2 sp, #(64+NUMSIZE*0)
#define ww sp, #(64+NUMSIZE*0)
#define resx sp, #(64+NUMSIZE*0)

#define yd sp, #(64+NUMSIZE*1)
#define y2a sp, #(64+NUMSIZE*1)

#define x2a sp, #(64+NUMSIZE*2)
#define zzx2 sp, #(64+NUMSIZE*2)

#define zz sp, #(64+NUMSIZE*3)
#define t1 sp, #(64+NUMSIZE*3)

#define t2 sp, #(64+NUMSIZE*4)
#define zzx1 sp, #(64+NUMSIZE*4)
#define resy sp, #(64+NUMSIZE*4)

#define xd sp, #(64+NUMSIZE*5)
#define resz sp, #(64+NUMSIZE*5)

#define NSPACE (64+NUMSIZE*6)

// Corresponds exactly to bignum_mul_p384

#define mul_p384(P0,P1,P2)                      \
        ldp     x3, x4, [P1] __LF                  \
        ldp     x5, x6, [P1+16] __LF               \
        ldp     x7, x8, [P1+32] __LF               \
        ldp     x9, x10, [P2] __LF                 \
        ldp     x11, x12, [P2+16] __LF             \
        ldp     x13, x14, [P2+32] __LF             \
        subs    x3, x6, x3 __LF                    \
        sbcs    x4, x7, x4 __LF                    \
        sbcs    x5, x8, x5 __LF                    \
        csetm   x6, cc __LF                        \
        eor     x3, x3, x6 __LF                    \
        eor     x4, x4, x6 __LF                    \
        eor     x5, x5, x6 __LF                    \
        subs    x3, x3, x6 __LF                    \
        sbcs    x4, x4, x6 __LF                    \
        sbc     x5, x5, x6 __LF                    \
        subs    x7, x9, x12 __LF                   \
        sbcs    x8, x10, x13 __LF                  \
        sbcs    x9, x11, x14 __LF                  \
        csetm   x10, cc __LF                       \
        eor     x7, x7, x10 __LF                   \
        eor     x8, x8, x10 __LF                   \
        eor     x9, x9, x10 __LF                   \
        subs    x7, x7, x10 __LF                   \
        sbcs    x8, x8, x10 __LF                   \
        sbc     x9, x9, x10 __LF                   \
        eor     x6, x6, x10 __LF                   \
        mul     x10, x3, x7 __LF                   \
        mul     x11, x4, x8 __LF                   \
        mul     x12, x5, x9 __LF                   \
        umulh   x13, x3, x7 __LF                   \
        ldr     q0, [P1] __LF                      \
        umulh   x14, x4, x8 __LF                   \
        ldr     q1, [P2] __LF                      \
        umulh   x15, x5, x9 __LF                   \
        uzp2    v2.4s, v1.4s, v0.4s __LF           \
        adds    x11, x13, x11 __LF                 \
        xtn     v3.2s, v0.2d __LF                  \
        adcs    x12, x14, x12 __LF                 \
        xtn     v4.2s, v1.2d __LF                  \
        adc     x13, x15, xzr __LF                 \
        rev64   v1.4s, v1.4s __LF                  \
        adds    x14, x11, x10 __LF                 \
        umull   v5.2d, v3.2s, v4.2s __LF           \
        adcs    x15, x12, x11 __LF                 \
        umull   v6.2d, v3.2s, v2.2s __LF           \
        adcs    x16, x13, x12 __LF                 \
        uzp2    v7.4s, v0.4s, v0.4s __LF           \
        adc     x17, x13, xzr __LF                 \
        mul     v0.4s, v1.4s, v0.4s __LF           \
        adds    x15, x15, x10 __LF                 \
        movi    v1.2d, #0x000000ffffffff __LF      \
        adcs    x11, x16, x11 __LF                 \
        usra    v6.2d, v5.2d, #32 __LF             \
        adcs    x12, x17, x12 __LF                 \
        umull   v2.2d, v7.2s, v2.2s __LF           \
        adc     x13, x13, xzr __LF                 \
        uaddlp  v0.2d, v0.4s __LF                  \
        subs    x16, x3, x4 __LF                   \
        and     v1.16b, v6.16b, v1.16b __LF        \
        cneg    x16, x16, cc __LF                  \
        umlal   v1.2d, v7.2s, v4.2s __LF           \
        csetm   x17, cc __LF                       \
        shl     v0.2d, v0.2d, #32 __LF             \
        subs    x19, x8, x7 __LF                   \
        usra    v2.2d, v6.2d, #32 __LF             \
        cneg    x19, x19, cc __LF                  \
        umlal   v0.2d, v3.2s, v4.2s __LF           \
        mul     x20, x16, x19 __LF                 \
        usra    v2.2d, v1.2d, #32 __LF             \
        umulh   x16, x16, x19 __LF                 \
        ldr     q1, [P1+16] __LF                   \
        cinv    x17, x17, cc __LF                  \
        ldr     q3, [P2+16] __LF                   \
        eor     x16, x16, x17 __LF                 \
        uzp2    v4.4s, v3.4s, v1.4s __LF           \
        eor     x19, x20, x17 __LF                 \
        xtn     v5.2s, v1.2d __LF                  \
        cmn     x17, #1 __LF                       \
        xtn     v6.2s, v3.2d __LF                  \
        adcs    x14, x14, x19 __LF                 \
        rev64   v3.4s, v3.4s __LF                  \
        adcs    x15, x15, x16 __LF                 \
        umull   v7.2d, v5.2s, v6.2s __LF           \
        adcs    x11, x11, x17 __LF                 \
        umull   v16.2d, v5.2s, v4.2s __LF          \
        adcs    x12, x12, x17 __LF                 \
        uzp2    v17.4s, v1.4s, v1.4s __LF          \
        adc     x13, x13, x17 __LF                 \
        mul     v1.4s, v3.4s, v1.4s __LF           \
        subs    x3, x3, x5 __LF                    \
        movi    v3.2d, #0x000000ffffffff __LF      \
        cneg    x3, x3, cc __LF                    \
        usra    v16.2d, v7.2d, #32 __LF            \
        csetm   x16, cc __LF                       \
        umull   v4.2d, v17.2s, v4.2s __LF          \
        subs    x7, x9, x7 __LF                    \
        uaddlp  v1.2d, v1.4s __LF                  \
        cneg    x7, x7, cc __LF                    \
        and     v3.16b, v16.16b, v3.16b __LF       \
        mul     x17, x3, x7 __LF                   \
        umlal   v3.2d, v17.2s, v6.2s __LF          \
        umulh   x3, x3, x7 __LF                    \
        shl     v1.2d, v1.2d, #32 __LF             \
        cinv    x7, x16, cc __LF                   \
        usra    v4.2d, v16.2d, #32 __LF            \
        eor     x3, x3, x7 __LF                    \
        umlal   v1.2d, v5.2s, v6.2s __LF           \
        eor     x16, x17, x7 __LF                  \
        usra    v4.2d, v3.2d, #32 __LF             \
        cmn     x7, #1 __LF                        \
        ldr     q3, [P1+32] __LF                   \
        adcs    x15, x15, x16 __LF                 \
        ldr     q5, [P2+32] __LF                   \
        adcs    x3, x11, x3 __LF                   \
        uzp2    v6.4s, v5.4s, v3.4s __LF           \
        adcs    x11, x12, x7 __LF                  \
        xtn     v7.2s, v3.2d __LF                  \
        adc     x7, x13, x7 __LF                   \
        xtn     v16.2s, v5.2d __LF                 \
        subs    x4, x4, x5 __LF                    \
        rev64   v5.4s, v5.4s __LF                  \
        cneg    x4, x4, cc __LF                    \
        umull   v17.2d, v7.2s, v16.2s __LF         \
        csetm   x5, cc __LF                        \
        umull   v18.2d, v7.2s, v6.2s __LF          \
        subs    x8, x9, x8 __LF                    \
        uzp2    v19.4s, v3.4s, v3.4s __LF          \
        cneg    x8, x8, cc __LF                    \
        mul     v3.4s, v5.4s, v3.4s __LF           \
        mul     x9, x4, x8 __LF                    \
        movi    v5.2d, #0x000000ffffffff __LF      \
        umulh   x4, x4, x8 __LF                    \
        usra    v18.2d, v17.2d, #32 __LF           \
        cinv    x5, x5, cc __LF                    \
        umull   v6.2d, v19.2s, v6.2s __LF          \
        eor     x4, x4, x5 __LF                    \
        uaddlp  v3.2d, v3.4s __LF                  \
        eor     x8, x9, x5 __LF                    \
        and     v5.16b, v18.16b, v5.16b __LF       \
        cmn     x5, #1 __LF                        \
        umlal   v5.2d, v19.2s, v16.2s __LF         \
        adcs    x3, x3, x8 __LF                    \
        shl     v3.2d, v3.2d, #32 __LF             \
        adcs    x4, x11, x4 __LF                   \
        usra    v6.2d, v18.2d, #32 __LF            \
        adc     x5, x7, x5 __LF                    \
        umlal   v3.2d, v7.2s, v16.2s __LF          \
        mov     x7, v0.d[0] __LF                   \
        usra    v6.2d, v5.2d, #32 __LF             \
        mov     x8, v2.d[0] __LF                   \
        mov     x9, v0.d[1] __LF                   \
        mov     x11, v2.d[1] __LF                  \
        mov     x12, v1.d[0] __LF                  \
        mov     x13, v4.d[0] __LF                  \
        adds    x8, x8, x9 __LF                    \
        adcs    x9, x11, x12 __LF                  \
        adc     x11, x13, xzr __LF                 \
        adds    x12, x8, x7 __LF                   \
        adcs    x13, x9, x8 __LF                   \
        adcs    x16, x11, x9 __LF                  \
        adc     x17, x11, xzr __LF                 \
        adds    x13, x13, x7 __LF                  \
        adcs    x8, x16, x8 __LF                   \
        adcs    x9, x17, x9 __LF                   \
        adc     x11, x11, xzr __LF                 \
        ldp     x16, x17, [P1] __LF                \
        ldp     x19, x20, [P2] __LF                \
        subs    x16, x16, x17 __LF                 \
        cneg    x16, x16, cc __LF                  \
        csetm   x17, cc __LF                       \
        subs    x19, x20, x19 __LF                 \
        cneg    x19, x19, cc __LF                  \
        mul     x20, x16, x19 __LF                 \
        umulh   x16, x16, x19 __LF                 \
        cinv    x17, x17, cc __LF                  \
        eor     x16, x16, x17 __LF                 \
        eor     x19, x20, x17 __LF                 \
        cmn     x17, #1 __LF                       \
        adcs    x12, x12, x19 __LF                 \
        adcs    x13, x13, x16 __LF                 \
        adcs    x8, x8, x17 __LF                   \
        adcs    x9, x9, x17 __LF                   \
        adc     x11, x11, x17 __LF                 \
        ldr     x16, [P1] __LF                     \
        ldr     x17, [P1+16] __LF                  \
        ldr     x19, [P2] __LF                     \
        ldr     x20, [P2+16] __LF                  \
        subs    x16, x16, x17 __LF                 \
        cneg    x16, x16, cc __LF                  \
        csetm   x17, cc __LF                       \
        subs    x19, x20, x19 __LF                 \
        cneg    x19, x19, cc __LF                  \
        mul     x20, x16, x19 __LF                 \
        umulh   x16, x16, x19 __LF                 \
        cinv    x17, x17, cc __LF                  \
        eor     x16, x16, x17 __LF                 \
        eor     x19, x20, x17 __LF                 \
        cmn     x17, #1 __LF                       \
        adcs    x13, x13, x19 __LF                 \
        adcs    x8, x8, x16 __LF                   \
        adcs    x9, x9, x17 __LF                   \
        adc     x11, x11, x17 __LF                 \
        ldp     x16, x17, [P1+8] __LF              \
        ldp     x19, x20, [P2+8] __LF              \
        subs    x16, x16, x17 __LF                 \
        cneg    x16, x16, cc __LF                  \
        csetm   x17, cc __LF                       \
        subs    x19, x20, x19 __LF                 \
        cneg    x19, x19, cc __LF                  \
        mul     x20, x16, x19 __LF                 \
        umulh   x16, x16, x19 __LF                 \
        cinv    x17, x17, cc __LF                  \
        eor     x16, x16, x17 __LF                 \
        eor     x19, x20, x17 __LF                 \
        cmn     x17, #1 __LF                       \
        adcs    x8, x8, x19 __LF                   \
        adcs    x9, x9, x16 __LF                   \
        adc     x11, x11, x17 __LF                 \
        stp     x7, x12, [sp, #32] __LF            \
        str     x13, [sp, #48] __LF                \
        adds    x7, x7, x8 __LF                    \
        adcs    x12, x12, x9 __LF                  \
        adcs    x13, x13, x11 __LF                 \
        adcs    x8, x8, xzr __LF                   \
        adcs    x9, x9, xzr __LF                   \
        adcs    x11, x11, xzr __LF                 \
        adc     x16, xzr, xzr __LF                 \
        cmn     x6, #1 __LF                        \
        eor     x10, x10, x6 __LF                  \
        eor     x14, x14, x6 __LF                  \
        eor     x15, x15, x6 __LF                  \
        eor     x3, x3, x6 __LF                    \
        eor     x4, x4, x6 __LF                    \
        eor     x5, x5, x6 __LF                    \
        adcs    x7, x7, x10 __LF                   \
        adcs    x10, x12, x14 __LF                 \
        adcs    x12, x13, x15 __LF                 \
        adcs    x3, x8, x3 __LF                    \
        adcs    x4, x9, x4 __LF                    \
        adcs    x5, x11, x5 __LF                   \
        adcs    x8, x16, x6 __LF                   \
        adc     x6, xzr, x6 __LF                   \
        mov     x9, v1.d[1] __LF                   \
        mov     x11, v4.d[1] __LF                  \
        mov     x13, v3.d[0] __LF                  \
        mov     x14, v6.d[0] __LF                  \
        mov     x15, v3.d[1] __LF                  \
        mov     x16, v6.d[1] __LF                  \
        adds    x11, x11, x13 __LF                 \
        adcs    x13, x14, x15 __LF                 \
        adc     x14, x16, xzr __LF                 \
        adds    x15, x11, x9 __LF                  \
        adcs    x16, x13, x11 __LF                 \
        adcs    x17, x14, x13 __LF                 \
        adc     x19, x14, xzr __LF                 \
        adds    x16, x16, x9 __LF                  \
        adcs    x11, x17, x11 __LF                 \
        adcs    x13, x19, x13 __LF                 \
        adc     x14, x14, xzr __LF                 \
        ldp     x17, x19, [P1+24] __LF             \
        ldp     x20, x21, [P2+24] __LF             \
        subs    x17, x17, x19 __LF                 \
        cneg    x17, x17, cc __LF                  \
        csetm   x19, cc __LF                       \
        subs    x20, x21, x20 __LF                 \
        cneg    x20, x20, cc __LF                  \
        mul     x21, x17, x20 __LF                 \
        umulh   x17, x17, x20 __LF                 \
        cinv    x19, x19, cc __LF                  \
        eor     x17, x17, x19 __LF                 \
        eor     x20, x21, x19 __LF                 \
        cmn     x19, #1 __LF                       \
        adcs    x15, x15, x20 __LF                 \
        adcs    x16, x16, x17 __LF                 \
        adcs    x11, x11, x19 __LF                 \
        adcs    x13, x13, x19 __LF                 \
        adc     x14, x14, x19 __LF                 \
        ldr     x17, [P1+24] __LF                  \
        ldr     x19, [P1+40] __LF                  \
        ldr     x20, [P2+24] __LF                  \
        ldr     x21, [P2+40] __LF                  \
        subs    x17, x17, x19 __LF                 \
        cneg    x17, x17, cc __LF                  \
        csetm   x19, cc __LF                       \
        subs    x20, x21, x20 __LF                 \
        cneg    x20, x20, cc __LF                  \
        mul     x21, x17, x20 __LF                 \
        umulh   x17, x17, x20 __LF                 \
        cinv    x19, x19, cc __LF                  \
        eor     x17, x17, x19 __LF                 \
        eor     x20, x21, x19 __LF                 \
        cmn     x19, #1 __LF                       \
        adcs    x16, x16, x20 __LF                 \
        adcs    x11, x11, x17 __LF                 \
        adcs    x13, x13, x19 __LF                 \
        adc     x14, x14, x19 __LF                 \
        ldp     x1, x17, [P1+32] __LF              \
        ldp     x2, x19, [P2+32] __LF              \
        subs    x1, x1, x17 __LF                   \
        cneg    x1, x1, cc __LF                    \
        csetm   x17, cc __LF                       \
        subs    x2, x19, x2 __LF                   \
        cneg    x2, x2, cc __LF                    \
        mul     x19, x1, x2 __LF                   \
        umulh   x1, x1, x2 __LF                    \
        cinv    x2, x17, cc __LF                   \
        eor     x1, x1, x2 __LF                    \
        eor     x17, x19, x2 __LF                  \
        cmn     x2, #1 __LF                        \
        adcs    x11, x11, x17 __LF                 \
        adcs    x1, x13, x1 __LF                   \
        adc     x2, x14, x2 __LF                   \
        adds    x13, x11, x9 __LF                  \
        adcs    x14, x1, x15 __LF                  \
        adcs    x17, x2, x16 __LF                  \
        adcs    x11, x11, xzr __LF                 \
        adcs    x1, x1, xzr __LF                   \
        adc     x2, x2, xzr __LF                   \
        adds    x7, x7, x9 __LF                    \
        adcs    x9, x10, x15 __LF                  \
        adcs    x10, x12, x16 __LF                 \
        adcs    x3, x3, x13 __LF                   \
        adcs    x4, x4, x14 __LF                   \
        adcs    x5, x5, x17 __LF                   \
        adcs    x8, x8, x11 __LF                   \
        adcs    x1, x6, x1 __LF                    \
        adc     x2, x6, x2 __LF                    \
        ldp     x6, x11, [sp, #32] __LF            \
        ldr     x12, [sp, #48] __LF                \
        lsl     x13, x3, #32 __LF                  \
        lsr     x14, x3, #32 __LF                  \
        orr     x14, x14, x4, lsl #32 __LF         \
        lsr     x15, x4, #32 __LF                  \
        orr     x15, x15, x5, lsl #32 __LF         \
        lsr     x16, x5, #32 __LF                  \
        orr     x16, x16, x8, lsl #32 __LF         \
        lsr     x17, x8, #32 __LF                  \
        orr     x17, x17, x1, lsl #32 __LF         \
        lsr     x19, x1, #32 __LF                  \
        orr     x19, x19, x2, lsl #32 __LF         \
        lsr     x20, x2, #32 __LF                  \
        adds    x6, x6, x3 __LF                    \
        adcs    x11, x11, x4 __LF                  \
        adcs    x12, x12, x5 __LF                  \
        adcs    x7, x7, x8 __LF                    \
        adcs    x9, x9, x1 __LF                    \
        adcs    x10, x10, x2 __LF                  \
        adc     x21, xzr, xzr __LF                 \
        adds    x3, x14, x3 __LF                   \
        adcs    x4, x15, x4 __LF                   \
        adcs    x5, x16, x5 __LF                   \
        adcs    x8, x17, x8 __LF                   \
        adcs    x1, x19, x1 __LF                   \
        adcs    x2, x20, x2 __LF                   \
        adc     x22, xzr, xzr __LF                 \
        adds    x11, x11, x13 __LF                 \
        adcs    x3, x12, x3 __LF                   \
        adcs    x4, x7, x4 __LF                    \
        adcs    x5, x9, x5 __LF                    \
        adcs    x7, x10, x8 __LF                   \
        adcs    x1, x21, x1 __LF                   \
        adcs    x2, x2, xzr __LF                   \
        adc     x8, x22, xzr __LF                  \
        subs    x6, x6, x13 __LF                   \
        sbcs    x9, x11, x14 __LF                  \
        sbcs    x3, x3, x15 __LF                   \
        sbcs    x4, x4, x16 __LF                   \
        sbcs    x5, x5, x17 __LF                   \
        sbcs    x7, x7, x19 __LF                   \
        sbcs    x1, x1, x20 __LF                   \
        sbcs    x2, x2, xzr __LF                   \
        sbc     x8, x8, xzr __LF                   \
        lsl     x10, x1, #32 __LF                  \
        lsr     x11, x1, #32 __LF                  \
        orr     x11, x11, x2, lsl #32 __LF         \
        lsr     x12, x2, #32 __LF                  \
        orr     x12, x12, x8, lsl #32 __LF         \
        adds    x13, x2, x10 __LF                  \
        adcs    x14, x1, x11 __LF                  \
        adcs    x2, x2, x12 __LF                   \
        adc     x15, x8, xzr __LF                  \
        sub     x8, x12, x8 __LF                   \
        subs    x1, x1, x10 __LF                   \
        sbcs    x10, x13, x11 __LF                 \
        sbcs    x8, x14, x8 __LF                   \
        sbcs    x2, x2, xzr __LF                   \
        sbc     x11, x15, xzr __LF                 \
        mov     x12, #0xffffffff __LF              \
        mov     x13, #1 __LF                       \
        subs    x14, x1, x12 __LF                  \
        adcs    x12, x10, x12 __LF                 \
        adcs    x13, x8, x13 __LF                  \
        adcs    x15, x2, xzr __LF                  \
        adc     x16, x11, xzr __LF                 \
        adds    x1, x6, x1 __LF                    \
        adcs    x10, x9, x10 __LF                  \
        adcs    x8, x3, x8 __LF                    \
        adcs    x2, x4, x2 __LF                    \
        adcs    x11, x5, x11 __LF                  \
        adc     x17, x7, xzr __LF                  \
        adds    x6, x6, x14 __LF                   \
        adcs    x9, x9, x12 __LF                   \
        adcs    x3, x3, x13 __LF                   \
        adcs    x4, x4, x15 __LF                   \
        adcs    x5, x5, x16 __LF                   \
        adcs    x7, x7, xzr __LF                   \
        csel    x1, x6, x1, cs __LF                \
        csel    x6, x9, x10, cs __LF               \
        csel    x3, x3, x8, cs __LF                \
        csel    x2, x4, x2, cs __LF                \
        csel    x4, x5, x11, cs __LF               \
        csel    x5, x7, x17, cs __LF               \
        stp     x1, x6, [P0] __LF                  \
        stp     x3, x2, [P0+16] __LF               \
        stp     x4, x5, [P0+32]

// Corresponds exactly to bignum_sqr_p384

#define sqr_p384(P0,P1)                         \
        ldp     x3, x4, [P1] __LF                  \
        movi    v0.2d, #0xffffffff __LF            \
        ldp     x5, x6, [P1+16] __LF               \
        ldp     x7, x8, [P1+32] __LF               \
        subs    x9, x3, x6 __LF                    \
        ldr     q1, [P1] __LF                      \
        sbcs    x10, x4, x7 __LF                   \
        sbcs    x11, x5, x8 __LF                   \
        csetm   x12, cc __LF                       \
        ext     v2.16b, v1.16b, v1.16b, #8 __LF    \
        eor     x9, x9, x12 __LF                   \
        eor     x10, x10, x12 __LF                 \
        eor     x11, x11, x12 __LF                 \
        shrn    v3.2s, v1.2d, #32 __LF             \
        subs    x9, x9, x12 __LF                   \
        sbcs    x10, x10, x12 __LF                 \
        sbc     x11, x11, x12 __LF                 \
        zip1    v1.2s, v1.2s, v2.2s __LF           \
        mul     x12, x3, x4 __LF                   \
        umulh   x13, x3, x4 __LF                   \
        mul     x14, x3, x5 __LF                   \
        umull   v2.2d, v3.2s, v3.2s __LF           \
        umulh   x3, x3, x5 __LF                    \
        mul     x15, x4, x5 __LF                   \
        umulh   x4, x4, x5 __LF                    \
        umull   v3.2d, v3.2s, v1.2s __LF           \
        adds    x5, x13, x14 __LF                  \
        adcs    x3, x3, x15 __LF                   \
        adc     x4, x4, xzr __LF                   \
        umull   v1.2d, v1.2s, v1.2s __LF           \
        adds    x12, x12, x12 __LF                 \
        adcs    x5, x5, x5 __LF                    \
        adcs    x3, x3, x3 __LF                    \
        mov     v4.16b, v3.16b __LF                \
        adcs    x4, x4, x4 __LF                    \
        adc     x13, xzr, xzr __LF                 \
        usra    v4.2d, v1.2d, #32 __LF             \
        and     v5.16b, v4.16b, v0.16b __LF        \
        add     v3.2d, v5.2d, v3.2d __LF           \
        usra    v2.2d, v3.2d, #32 __LF             \
        sli     v1.2d, v3.2d, #32 __LF             \
        mov     x14, v1.d[0] __LF                  \
        usra    v2.2d, v4.2d, #32 __LF             \
        mov     x15, v2.d[0] __LF                  \
        mov     x16, v1.d[1] __LF                  \
        mov     x17, v2.d[1] __LF                  \
        ldr     q1, [P1+16] __LF                   \
        ext     v2.16b, v1.16b, v1.16b, #8 __LF    \
        shrn    v3.2s, v1.2d, #32 __LF             \
        zip1    v1.2s, v1.2s, v2.2s __LF           \
        umull   v2.2d, v3.2s, v3.2s __LF           \
        umull   v3.2d, v3.2s, v1.2s __LF           \
        umull   v1.2d, v1.2s, v1.2s __LF           \
        mov     v4.16b, v3.16b __LF                \
        usra    v4.2d, v1.2d, #32 __LF             \
        and     v5.16b, v4.16b, v0.16b __LF        \
        add     v3.2d, v5.2d, v3.2d __LF           \
        usra    v2.2d, v3.2d, #32 __LF             \
        sli     v1.2d, v3.2d, #32 __LF             \
        mov     x19, v1.d[0] __LF                  \
        usra    v2.2d, v4.2d, #32 __LF             \
        mov     x20, v2.d[0] __LF                  \
        adds    x12, x12, x15 __LF                 \
        ldr     q3, [P1+32] __LF                   \
        adcs    x1, x5, x16 __LF                   \
        adcs    x3, x3, x17 __LF                   \
        adcs    x4, x4, x19 __LF                   \
        ext     v4.16b, v3.16b, v3.16b, #8 __LF    \
        adc     x5, x13, x20 __LF                  \
        adds    x13, x14, x3 __LF                  \
        adcs    x15, x12, x4 __LF                  \
        shrn    v5.2s, v3.2d, #32 __LF             \
        adcs    x16, x1, x5 __LF                   \
        adcs    x3, x3, xzr __LF                   \
        adcs    x4, x4, xzr __LF                   \
        zip1    v3.2s, v3.2s, v4.2s __LF           \
        adcs    x5, x5, xzr __LF                   \
        adc     x17, xzr, xzr __LF                 \
        mul     x19, x6, x7 __LF                   \
        umull   v4.2d, v5.2s, v5.2s __LF           \
        umulh   x20, x6, x7 __LF                   \
        mul     x21, x6, x8 __LF                   \
        umulh   x6, x6, x8 __LF                    \
        umull   v5.2d, v5.2s, v3.2s __LF           \
        mul     x22, x7, x8 __LF                   \
        umulh   x7, x7, x8 __LF                    \
        adds    x8, x20, x21 __LF                  \
        umull   v3.2d, v3.2s, v3.2s __LF           \
        adcs    x6, x6, x22 __LF                   \
        adc     x7, x7, xzr __LF                   \
        adds    x19, x19, x19 __LF                 \
        mov     v6.16b, v5.16b __LF                \
        adcs    x8, x8, x8 __LF                    \
        adcs    x6, x6, x6 __LF                    \
        adcs    x7, x7, x7 __LF                    \
        usra    v6.2d, v3.2d, #32 __LF             \
        adc     x20, xzr, xzr __LF                 \
        mov     x21, v1.d[1] __LF                  \
        mov     x22, v2.d[1] __LF                  \
        and     v0.16b, v6.16b, v0.16b __LF        \
        add     v0.2d, v0.2d, v5.2d __LF           \
        usra    v4.2d, v0.2d, #32 __LF             \
        sli     v3.2d, v0.2d, #32 __LF             \
        mov     x23, v3.d[0] __LF                  \
        usra    v4.2d, v6.2d, #32 __LF             \
        mov     x24, v4.d[0] __LF                  \
        mov     x25, v3.d[1] __LF                  \
        mov     x26, v4.d[1] __LF                  \
        adds    x19, x19, x22 __LF                 \
        adcs    x8, x8, x23 __LF                   \
        adcs    x6, x6, x24 __LF                   \
        adcs    x7, x7, x25 __LF                   \
        adc     x20, x20, x26 __LF                 \
        adds    x22, x6, x21 __LF                  \
        adcs    x23, x7, x19 __LF                  \
        adcs    x24, x20, x8 __LF                  \
        adcs    x6, x6, xzr __LF                   \
        adcs    x7, x7, xzr __LF                   \
        adc     x20, x20, xzr __LF                 \
        adds    x13, x13, x21 __LF                 \
        adcs    x15, x15, x19 __LF                 \
        adcs    x8, x16, x8 __LF                   \
        adcs    x3, x3, x22 __LF                   \
        adcs    x4, x4, x23 __LF                   \
        adcs    x5, x5, x24 __LF                   \
        adcs    x6, x17, x6 __LF                   \
        adcs    x7, xzr, x7 __LF                   \
        adc     x16, xzr, x20 __LF                 \
        mul     x17, x9, x10 __LF                  \
        umulh   x19, x9, x10 __LF                  \
        mul     x20, x9, x11 __LF                  \
        umulh   x21, x9, x11 __LF                  \
        mul     x22, x10, x11 __LF                 \
        umulh   x23, x10, x11 __LF                 \
        adds    x19, x19, x20 __LF                 \
        adcs    x20, x21, x22 __LF                 \
        adc     x21, x23, xzr __LF                 \
        adds    x17, x17, x17 __LF                 \
        adcs    x19, x19, x19 __LF                 \
        adcs    x20, x20, x20 __LF                 \
        adcs    x21, x21, x21 __LF                 \
        adc     x22, xzr, xzr __LF                 \
        mul     x23, x9, x9 __LF                   \
        umulh   x9, x9, x9 __LF                    \
        mul     x24, x10, x10 __LF                 \
        umulh   x10, x10, x10 __LF                 \
        mul     x25, x11, x11 __LF                 \
        umulh   x11, x11, x11 __LF                 \
        adds    x9, x17, x9 __LF                   \
        adcs    x17, x19, x24 __LF                 \
        adcs    x10, x20, x10 __LF                 \
        adcs    x19, x21, x25 __LF                 \
        adc     x11, x22, x11 __LF                 \
        subs    x13, x13, x23 __LF                 \
        sbcs    x9, x15, x9 __LF                   \
        sbcs    x8, x8, x17 __LF                   \
        sbcs    x3, x3, x10 __LF                   \
        sbcs    x4, x4, x19 __LF                   \
        sbcs    x5, x5, x11 __LF                   \
        sbcs    x6, x6, xzr __LF                   \
        sbcs    x7, x7, xzr __LF                   \
        sbc     x10, x16, xzr __LF                 \
        lsl     x11, x3, #32 __LF                  \
        lsr     x15, x3, #32 __LF                  \
        orr     x15, x15, x4, lsl #32 __LF         \
        lsr     x16, x4, #32 __LF                  \
        orr     x16, x16, x5, lsl #32 __LF         \
        lsr     x17, x5, #32 __LF                  \
        orr     x17, x17, x6, lsl #32 __LF         \
        lsr     x19, x6, #32 __LF                  \
        orr     x19, x19, x7, lsl #32 __LF         \
        lsr     x20, x7, #32 __LF                  \
        orr     x20, x20, x10, lsl #32 __LF        \
        lsr     x21, x10, #32 __LF                 \
        adds    x14, x14, x3 __LF                  \
        adcs    x12, x12, x4 __LF                  \
        adcs    x1, x1, x5 __LF                    \
        adcs    x13, x13, x6 __LF                  \
        adcs    x9, x9, x7 __LF                    \
        adcs    x8, x8, x10 __LF                   \
        adc     x22, xzr, xzr __LF                 \
        adds    x3, x15, x3 __LF                   \
        adcs    x4, x16, x4 __LF                   \
        adcs    x5, x17, x5 __LF                   \
        adcs    x6, x19, x6 __LF                   \
        adcs    x7, x20, x7 __LF                   \
        adcs    x10, x21, x10 __LF                 \
        adc     x23, xzr, xzr __LF                 \
        adds    x12, x12, x11 __LF                 \
        adcs    x1, x1, x3 __LF                    \
        adcs    x3, x13, x4 __LF                   \
        adcs    x4, x9, x5 __LF                    \
        adcs    x5, x8, x6 __LF                    \
        adcs    x6, x22, x7 __LF                   \
        adcs    x7, x10, xzr __LF                  \
        adc     x8, x23, xzr __LF                  \
        subs    x9, x14, x11 __LF                  \
        sbcs    x10, x12, x15 __LF                 \
        sbcs    x1, x1, x16 __LF                   \
        sbcs    x3, x3, x17 __LF                   \
        sbcs    x4, x4, x19 __LF                   \
        sbcs    x5, x5, x20 __LF                   \
        sbcs    x6, x6, x21 __LF                   \
        sbcs    x7, x7, xzr __LF                   \
        sbc     x8, x8, xzr __LF                   \
        lsl     x11, x6, #32 __LF                  \
        lsr     x12, x6, #32 __LF                  \
        orr     x12, x12, x7, lsl #32 __LF         \
        lsr     x13, x7, #32 __LF                  \
        orr     x13, x13, x8, lsl #32 __LF         \
        adds    x14, x7, x11 __LF                  \
        adcs    x15, x6, x12 __LF                  \
        adcs    x7, x7, x13 __LF                   \
        adc     x16, x8, xzr __LF                  \
        sub     x8, x13, x8 __LF                   \
        subs    x6, x6, x11 __LF                   \
        sbcs    x11, x14, x12 __LF                 \
        sbcs    x8, x15, x8 __LF                   \
        sbcs    x7, x7, xzr __LF                   \
        sbc     x12, x16, xzr __LF                 \
        mov     x13, #0xffffffff __LF              \
        mov     x14, #1 __LF                       \
        subs    x15, x6, x13 __LF                  \
        adcs    x13, x11, x13 __LF                 \
        adcs    x14, x8, x14 __LF                  \
        adcs    x16, x7, xzr __LF                  \
        adc     x17, x12, xzr __LF                 \
        adds    x6, x9, x6 __LF                    \
        adcs    x11, x10, x11 __LF                 \
        adcs    x8, x1, x8 __LF                    \
        adcs    x7, x3, x7 __LF                    \
        adcs    x12, x4, x12 __LF                  \
        adc     x19, x5, xzr __LF                  \
        adds    x9, x9, x15 __LF                   \
        adcs    x10, x10, x13 __LF                 \
        adcs    x1, x1, x14 __LF                   \
        adcs    x3, x3, x16 __LF                   \
        adcs    x4, x4, x17 __LF                   \
        adcs    x5, x5, xzr __LF                   \
        csel    x6, x9, x6, cs __LF                \
        csel    x9, x10, x11, cs __LF              \
        csel    x1, x1, x8, cs __LF                \
        csel    x3, x3, x7, cs __LF                \
        csel    x4, x4, x12, cs __LF               \
        csel    x5, x5, x19, cs __LF               \
        stp     x6, x9, [P0] __LF                  \
        stp     x1, x3, [P0+16] __LF               \
        stp     x4, x5, [P0+32]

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

S2N_BN_SYMBOL(p384_jmixadd):
        CFI_START

// Save regs and make room on stack for temporary variables. The field
// operations use x1-x17 and x19-x26, and the input pointers are kept in
// x27 and x28 and the output pointer in x0, none of which they modify.
// The stack area from sp+32 to sp+56 is used by mul_p384 as scratch
// space, so the temporaries start at sp+64.
// The frame offsets are written as numerals (NSPACE = 352 here)
// because the AWS-LC FIPS delocator rejects composite expressions.

        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,352,360)
        CFI_STACKSAVE2X(x21,x22,368,376)
        CFI_STACKSAVE2X(x23,x24,384,392)
        CFI_STACKSAVE2X(x25,x26,400,408)
        CFI_STACKSAVE2X(x27,x28,416,424)

// Move the input arguments to stable places

        mov     input_x, x1
        mov     input_y, x2

// Main code, just a sequence of basic field operations
// 8 * multiply + 3 * square + 7 * subtract

        sqr_p384(zp2,z_1)
        mul_p384(y2a,z_1,y_2)

        mul_p384(x2a,zp2,x_2)
        mul_p384(y2a,zp2,y2a)

        sub_p384(xd,x2a,x_1)
        sub_p384(yd,y2a,y_1)

        sqr_p384(zz,xd)
        sqr_p384(ww,yd)

        mul_p384(zzx1,zz,x_1)
        mul_p384(zzx2,zz,x2a)

        sub_p384(resx,ww,zzx1)
        sub_p384(t1,zzx2,zzx1)

        mul_p384(resz,xd,z_1)

        sub_p384(resx,resx,zzx2)

        sub_p384(t2,zzx1,resx)

        mul_p384(t1,t1,y_1)
        mul_p384(t2,yd,t2)

        sub_p384(resy,t2,t1)

// Test if z_1 = 0 to decide if p1 = 0 (up to projective equivalence)

        ldp     x24, x1, [z_1]
        ldp     x2, x3, [z_1+16]
        ldp     x4, x5, [z_1+32]
        orr     x6, x24, x1
        orr     x7, x2, x3
        orr     x8, x4, x5
        orr     x6, x6, x7
        orr     x6, x6, x8
        cmp     x6, xzr

// Multiplex: if p1 <> 0 just copy the computed result from the staging area.
// If p1 = 0 then return the point p2 augmented with a z = 1 coordinate,
// hence giving 0 + p2 = p2 for the final result.

        ldp     x24, x1, [resx]
        ldp     x19, x20, [x_2]
        csel    x24, x24, x19, ne
        csel    x1, x1, x20, ne
        ldp     x2, x3, [resx+16]
        ldp     x19, x20, [x_2+16]
        csel    x2, x2, x19, ne
        csel    x3, x3, x20, ne
        ldp     x4, x5, [resx+32]
        ldp     x19, x20, [x_2+32]
        csel    x4, x4, x19, ne
        csel    x5, x5, x20, ne

        ldp     x6, x7, [resy]
        ldp     x19, x20, [y_2]
        csel    x6, x6, x19, ne
        csel    x7, x7, x20, ne
        ldp     x8, x9, [resy+16]
        ldp     x19, x20, [y_2+16]
        csel    x8, x8, x19, ne
        csel    x9, x9, x20, ne
        ldp     x10, x11, [resy+32]
        ldp     x19, x20, [y_2+32]
        csel    x10, x10, x19, ne
        csel    x11, x11, x20, ne

        ldp     x12, x13, [resz]
        mov     x19, #1
        csel    x12, x12, x19, ne
        csel    x13, x13, xzr, ne
        ldp     x14, x15, [resz+16]
        csel    x14, x14, xzr, ne
        csel    x15, x15, xzr, ne
        ldp     x16, x17, [resz+32]
        csel    x16, x16, xzr, ne
        csel    x17, x17, xzr, ne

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

        CFI_STACKLOAD2(x19,x20,352)
        CFI_STACKLOAD2(x21,x22,368)
        CFI_STACKLOAD2(x23,x24,384)
        CFI_STACKLOAD2(x25,x26,400)
        CFI_STACKLOAD2(x27,x28,416)
        CFI_INC_SP(432)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jmixadd)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
