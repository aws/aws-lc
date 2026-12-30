// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_384, z := (x * y) mod p_384
// Inputs x[6], y[6]; output z[6]
//
//    extern void bignum_mul_p384(uint64_t z[static 6],
//                                const uint64_t x[static 6],
//                                const uint64_t y[static 6]);
//
// Standard ARM ABI: X0 = z, X1 = x, X2 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p384)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_mul_p384):
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2N(x19,x20,64)
        CFI_STACKSAVE2X(x21,x22,16,24)

// Main computation
//
// This version is aimed at cores like Neoverse N1 where the scalar multiplier
// is relatively slow, so the 12-word product uses one level of Karatsuba on
// 3-word halves. Writing x = 2^192 * xh + xl and y = 2^192 * yh + yl,
//
//   x * y = L + 2^192 * (L + H + (xh - xl) * (yl - yh)) + 2^384 * H
//
// where L = xl * yl and H = xh * yh. The middle product is computed as
// M = |xh - xl| * |yl - yh| with its sign kept as a mask. Each of the 3x3
// products L, M and H is computed by the "arbitrary-degree Karatsuba" (ADK)
// method as in bignum_mul_6_12: the three diagonal products a[i] * b[i] plus
// three products (a[i] - a[j]) * (b[j] - b[i]) of signed differences. The
// six diagonal products x[i] * y[i] needed for L and H are computed using
// NEON, two at a time, from 32-bit pieces as in bignum_emontredc_8n. The
// remaining products use 24 scalar multiplier instructions (mul and umulh)
// rather than the 72 of a 6x6 schoolbook multiplication. The products are
// computed in the order M, L, H; the low three words of L are kept on the
// stack until the reduction.
//
// The product 2^384 * h + l is then reduced using the special form of p_384.
// Since p_384 = 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, we have
// 2^384 == c (mod p_384), and h * c = h + 2^128 * h + 2^64 * s - s, where
// s = 2^32 * h is a 7-word value formed with shifts. The first fold computes
// l + h * c < 2^513 using four carry chains. The part g of this above 2^384
// is at most c, and the second fold adds g * c, formed in the same way, to
// the low 384 bits, giving r < 2^384 + 2^259 < 2 * p_384. To shorten the
// final dependency chain, r + c = r - p_384 + 2^384 is formed alongside r,
// and its carry out shows whether r >= p_384, selecting r or r - p_384 as
// the fully reduced result. This works for any inputs < 2^384, whether or
// not they are reduced mod p_384.
//
// The scalar instructions appear in the natural order of this description,
// with the NEON instructions interleaved among them, and the register
// allocation is arbitrary.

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

// Restore registers and deallocate temporaries

        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,64)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
