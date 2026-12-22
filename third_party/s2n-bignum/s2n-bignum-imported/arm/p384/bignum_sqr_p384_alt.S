// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Square modulo p_384, z := (x^2) mod p_384
// Input x[6]; output z[6]
//
//    extern void bignum_sqr_p384_alt(uint64_t z[static 6],
//                                    const uint64_t x[static 6]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p384_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p384_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p384_alt)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_sqr_p384_alt):
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,64)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE1Z(x25,48)

// Main computation
//
// The 12-word square of x is formed from the cross products x[i] * x[j],
// i < j, which are doubled before the diagonal terms x[i]^2 are added.
//
// The product 2^384 * h + l is then reduced using the special form of p_384.
// Since p_384 = 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, we have
// 2^384 == c (mod p_384), and h * c = h + 2^128 * h + 2^64 * s - s, where
// s = 2^32 * h is a 7-word value formed with extr. The first fold computes
// l + h * c + 2^384 < 2^514 using four carry chains, the 2^384 being added
// for free in the carry out of l + h. The part g of this above 2^384 has
// 1 <= g <= c + 1, and the second fold adds g * c, formed in the same way,
// to the low 384 bits, giving a value t with c <= t < 2^384 + 2^259 and
// t == x^2 + c (mod p_384). So the fully reduced result is t - 2^384 if
// bit 384 of t is set and t - c = t + p_384 - 2^384 otherwise, and the final
// correction is just a masked addition of p_384 modulo 2^384, without any
// comparison. This works for any inputs < 2^384, whether or not they are
// reduced mod p_384.
//
// The instruction order was chosen by a simple list scheduler targeting
// Neoverse V2, and the register allocation is arbitrary. The product, the
// two folds and the final correction appear in that order, except that the
// constant 1 used in the first fold is set up at the start.

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x1, x7, [x1, #32]
        mov     x9, #1
        mul     x10, x3, x5
        umulh   x11, x3, x4
        mul     x12, x3, x6
        umulh   x13, x3, x5
        mul     x14, x3, x1
        umulh   x15, x3, x6
        umulh   x16, x3, x1
        mul     x17, x4, x5
        adds    x10, x10, x11
        adcs    x11, x12, x13
        adcs    x12, x14, x15
        mul     x13, x3, x7
        adcs    x13, x13, x16
        umulh   x14, x3, x7
        adc     x14, x14, xzr
        mul     x15, x4, x6
        umulh   x16, x4, x5
        adds    x11, x11, x17
        adcs    x12, x12, x15
        mul     x15, x4, x1
        adcs    x13, x13, x15
        mul     x15, x4, x7
        adcs    x14, x14, x15
        adc     x15, xzr, xzr
        umulh   x17, x4, x6
        umulh   x19, x4, x1
        umulh   x20, x4, x7
        mul     x21, x5, x6
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, x19
        adc     x15, x15, x20
        mul     x16, x5, x1
        umulh   x17, x5, x6
        mul     x19, x3, x4
        mul     x20, x5, x7
        adds    x13, x13, x21
        adcs    x14, x14, x16
        adcs    x15, x15, x20
        adc     x16, xzr, xzr
        umulh   x20, x5, x1
        umulh   x21, x3, x3
        umulh   x22, x5, x7
        mul     x23, x6, x1
        adds    x14, x14, x17
        adcs    x15, x15, x20
        adc     x16, x16, x22
        mul     x17, x4, x4
        umulh   x4, x4, x4
        adds    x15, x15, x23
        mul     x20, x6, x7
        adcs    x16, x16, x20
        adc     x20, xzr, xzr
        umulh   x22, x6, x1
        adds    x16, x16, x22
        umulh   x22, x6, x7
        adc     x20, x20, x22
        mul     x22, x1, x7
        adds    x20, x20, x22
        adc     x22, xzr, xzr
        adds    x19, x19, x19
        adcs    x10, x10, x10
        adcs    x11, x11, x11
        adcs    x12, x12, x12
        adcs    x13, x13, x13
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x16, x16, x16
        adcs    x20, x20, x20
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        adds    x19, x19, x21
        adcs    x10, x10, x17
        adcs    x4, x11, x4
        mul     x11, x5, x5
        adcs    x11, x12, x11
        umulh   x5, x5, x5
        adcs    x5, x13, x5
        mul     x12, x6, x6
        adcs    x12, x14, x12
        umulh   x6, x6, x6
        adcs    x6, x15, x6
        mul     x13, x1, x1
        adcs    x13, x16, x13
        umulh   x1, x1, x1
        adcs    x1, x20, x1
        mul     x14, x7, x7
        adcs    x14, x22, x14
        umulh   x7, x7, x7
        adc     x7, x23, x7
        mul     x3, x3, x3
        lsl     x15, x12, #32
        extr    x16, x6, x12, #32
        extr    x17, x13, x6, #32
        adds    x3, x3, x12
        adcs    x19, x19, x6
        adcs    x10, x10, x13
        adcs    x4, x4, x1
        adcs    x11, x11, x14
        adcs    x5, x5, x7
        adc     x20, x9, xzr
        subs    x3, x3, x15
        sbcs    x19, x19, x16
        sbcs    x10, x10, x17
        extr    x21, x1, x13, #32
        sbcs    x4, x4, x21
        extr    x22, x14, x1, #32
        sbcs    x11, x11, x22
        extr    x23, x7, x14, #32
        sbcs    x5, x5, x23
        lsr     x24, x7, #32
        sbcs    x20, x20, x24
        sbc     x25, xzr, xzr
        adds    x12, x16, x12
        adcs    x6, x17, x6
        adcs    x13, x21, x13
        adcs    x1, x22, x1
        adcs    x14, x23, x14
        adcs    x7, x24, x7
        adc     x16, xzr, xzr
        adds    x15, x19, x15
        adcs    x10, x10, x12
        adcs    x4, x4, x6
        adcs    x6, x11, x13
        adcs    x1, x5, x1
        adcs    x5, x20, x14
        adcs    x7, x25, x7
        adc     x11, x25, x16
        lsl     x12, x5, #32
        extr    x13, x7, x5, #32
        adds    x14, x7, x12
        adcs    x16, x5, x13
        extr    x17, x11, x7, #32
        adcs    x7, x7, x17
        adc     x19, x11, xzr
        subs    x5, x5, x12
        sbcs    x12, x14, x13
        sub     x11, x17, x11
        sbcs    x11, x16, x11
        sbcs    x7, x7, xzr
        sbc     x13, x19, xzr
        adds    x3, x3, x5
        adcs    x5, x15, x12
        adcs    x10, x10, x11
        adcs    x4, x4, x7
        adcs    x6, x6, x13
        adcs    x1, x1, xzr
        csetm   x8, cc
        and     x9, x8, #0x00000000ffffffff
        and     x11, x8, #0xffffffff00000000
        and     x12, x8, #0xfffffffffffffffe
        adds    x3, x3, x9
        adcs    x5, x5, x11
        adcs    x7, x10, x12
        adcs    x4, x4, x8
        adcs    x6, x6, x8
        adc     x1, x1, x8
        stp     x3, x5, [x0]
        stp     x7, x4, [x0, #16]
        stp     x6, x1, [x0, #32]

// Restore registers

        CFI_STACKLOAD1Z(x25,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,64)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p384_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
