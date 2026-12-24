// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Square modulo p_384, z := (x^2) mod p_384
// Input x[6]; output z[6]
//
//    extern void bignum_sqr_p384(uint64_t z[static 6],
//                                const uint64_t x[static 6]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p384)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_sqr_p384):
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,64)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)

// Main computation
//
// This version is aimed at cores like Neoverse N1 where the scalar multiplier
// is relatively slow, so the 12-word square uses one level of Karatsuba on
// 3-word halves. Writing x = 2^192 * xh + xl,
//
//   x^2 = L + 2^192 * (L + H - D) + 2^384 * H
//
// where L = xl^2, H = xh^2 and D = (xl - xh)^2 = |xl - xh|^2. Each of these
// 3-word squares is formed from its three cross products, doubled, plus its
// three diagonal squares. The six diagonal squares x[i]^2 needed for L and
// H are computed using NEON, two at a time, from 32-bit pieces as in
// bignum_ksqr_16_32, leaving 24 scalar multiplier instructions (mul and
// umulh) rather than the 42 of a 6-word squaring.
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
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        subs    x9, x3, x6
        ldr     q1, [x1]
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
        ldr     q1, [x1, #16]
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
        ldr     q3, [x1, #32]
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
        stp     x6, x9, [x0]
        stp     x1, x3, [x0, #16]
        stp     x4, x5, [x0, #32]

// Restore registers

        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,64)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
