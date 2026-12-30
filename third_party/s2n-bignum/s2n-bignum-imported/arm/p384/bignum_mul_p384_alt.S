// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_384, z := (x * y) mod p_384
// Inputs x[6], y[6]; output z[6]
//
//    extern void bignum_mul_p384_alt(uint64_t z[static 6],
//                                    const uint64_t x[static 6],
//                                    const uint64_t y[static 6]);
//
// Standard ARM ABI: X0 = z, X1 = x, X2 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p384_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p384_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p384_alt)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_mul_p384_alt):
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,64)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE1Z(x25,48)

// Main computation
//
// The 12-word product of x and y is formed by operand scanning, one row
// x * y[i] at a time.
//
// The product 2^384 * h + l is then reduced using the special form of p_384.
// Since p_384 = 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, we have
// 2^384 == c (mod p_384), and h * c = h + 2^128 * h + 2^64 * s - s, where
// s = 2^32 * h is a 7-word value formed with extr. The first fold computes
// l + h * c + 2^384 < 2^514 using four carry chains, the 2^384 being added
// for free in the carry out of l + h. The part g of this above 2^384 has
// 1 <= g <= c + 1, and the second fold adds g * c, formed in the same way,
// to the low 384 bits, giving a value t with c <= t < 2^384 + 2^259 and
// t == x * y + c (mod p_384). So the fully reduced result is t - 2^384 if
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
        ldp     x7, x8, [x2]
        mov     x10, #1
        ldp     x1, x11, [x1, #32]
        ldp     x12, x13, [x2, #16]
        ldp     x2, x14, [x2, #32]
        mul     x15, x4, x7
        umulh   x16, x3, x7
        mul     x17, x5, x7
        umulh   x19, x4, x7
        umulh   x20, x5, x7
        mul     x21, x3, x8
        mul     x22, x4, x8
        adds    x15, x15, x16
        adcs    x16, x17, x19
        mul     x17, x6, x7
        adcs    x17, x17, x20
        mul     x19, x1, x7
        umulh   x20, x6, x7
        adcs    x19, x19, x20
        mul     x20, x11, x7
        umulh   x23, x1, x7
        adcs    x20, x20, x23
        umulh   x23, x11, x7
        adc     x23, x23, xzr
        mul     x24, x5, x8
        adds    x15, x15, x21
        adcs    x16, x16, x22
        adcs    x17, x17, x24
        mul     x21, x6, x8
        adcs    x19, x19, x21
        mul     x21, x1, x8
        adcs    x20, x20, x21
        mul     x21, x11, x8
        adcs    x21, x23, x21
        adc     x22, xzr, xzr
        mul     x23, x3, x12
        mul     x24, x4, x12
        umulh   x25, x3, x8
        adds    x16, x16, x25
        umulh   x25, x4, x8
        adcs    x17, x17, x25
        umulh   x25, x5, x8
        adcs    x19, x19, x25
        umulh   x25, x6, x8
        adcs    x20, x20, x25
        umulh   x25, x1, x8
        adcs    x21, x21, x25
        umulh   x8, x11, x8
        adc     x8, x22, x8
        adds    x16, x16, x23
        adcs    x17, x17, x24
        mul     x22, x5, x12
        adcs    x19, x19, x22
        mul     x22, x6, x12
        adcs    x20, x20, x22
        mul     x22, x1, x12
        adcs    x21, x21, x22
        mul     x22, x11, x12
        adcs    x8, x8, x22
        adc     x22, xzr, xzr
        mul     x23, x3, x13
        mul     x7, x3, x7
        umulh   x24, x3, x12
        adds    x17, x17, x24
        umulh   x24, x4, x12
        adcs    x19, x19, x24
        umulh   x24, x5, x12
        adcs    x20, x20, x24
        umulh   x24, x6, x12
        adcs    x21, x21, x24
        umulh   x24, x1, x12
        adcs    x8, x8, x24
        umulh   x12, x11, x12
        adc     x12, x22, x12
        adds    x17, x17, x23
        mul     x22, x4, x13
        adcs    x19, x19, x22
        mul     x22, x5, x13
        adcs    x20, x20, x22
        mul     x22, x6, x13
        adcs    x21, x21, x22
        mul     x22, x1, x13
        adcs    x8, x8, x22
        mul     x22, x11, x13
        adcs    x12, x12, x22
        adc     x22, xzr, xzr
        umulh   x23, x3, x13
        adds    x19, x19, x23
        umulh   x23, x4, x13
        adcs    x20, x20, x23
        umulh   x23, x5, x13
        adcs    x21, x21, x23
        umulh   x23, x6, x13
        adcs    x8, x8, x23
        umulh   x23, x1, x13
        adcs    x12, x12, x23
        umulh   x13, x11, x13
        adc     x13, x22, x13
        mul     x22, x3, x2
        adds    x19, x19, x22
        mul     x22, x4, x2
        adcs    x20, x20, x22
        mul     x22, x5, x2
        adcs    x21, x21, x22
        mul     x22, x6, x2
        adcs    x8, x8, x22
        mul     x22, x1, x2
        adcs    x12, x12, x22
        mul     x22, x11, x2
        adcs    x13, x13, x22
        adc     x22, xzr, xzr
        umulh   x23, x3, x2
        adds    x20, x20, x23
        umulh   x23, x4, x2
        adcs    x21, x21, x23
        umulh   x23, x5, x2
        adcs    x8, x8, x23
        umulh   x23, x6, x2
        adcs    x12, x12, x23
        umulh   x23, x1, x2
        adcs    x13, x13, x23
        umulh   x2, x11, x2
        adc     x2, x22, x2
        mul     x22, x3, x14
        umulh   x3, x3, x14
        adds    x20, x20, x22
        mul     x22, x4, x14
        adcs    x21, x21, x22
        mul     x22, x5, x14
        adcs    x8, x8, x22
        mul     x22, x6, x14
        adcs    x12, x12, x22
        mul     x22, x1, x14
        adcs    x13, x13, x22
        mul     x22, x11, x14
        adcs    x2, x2, x22
        adc     x22, xzr, xzr
        umulh   x4, x4, x14
        adds    x3, x21, x3
        adcs    x4, x8, x4
        umulh   x5, x5, x14
        adcs    x5, x12, x5
        umulh   x6, x6, x14
        adcs    x6, x13, x6
        umulh   x1, x1, x14
        adcs    x1, x2, x1
        umulh   x2, x11, x14
        adc     x2, x22, x2
        adds    x7, x7, x3
        adcs    x8, x15, x4
        adcs    x11, x16, x5
        adcs    x12, x17, x6
        adcs    x13, x19, x1
        adcs    x14, x20, x2
        adc     x15, x10, xzr
        lsl     x16, x3, #32
        extr    x17, x4, x3, #32
        adds    x3, x17, x3
        extr    x19, x5, x4, #32
        adcs    x4, x19, x4
        extr    x20, x6, x5, #32
        adcs    x5, x20, x5
        extr    x21, x1, x6, #32
        adcs    x6, x21, x6
        extr    x22, x2, x1, #32
        adcs    x1, x22, x1
        lsr     x23, x2, #32
        adcs    x2, x23, x2
        adc     x24, xzr, xzr
        adds    x8, x8, x16
        adcs    x3, x11, x3
        adcs    x4, x12, x4
        adcs    x5, x13, x5
        adcs    x6, x14, x6
        adcs    x1, x15, x1
        adcs    x2, x2, xzr
        adc     x11, x24, xzr
        subs    x7, x7, x16
        sbcs    x8, x8, x17
        sbcs    x3, x3, x19
        sbcs    x4, x4, x20
        sbcs    x5, x5, x21
        sbcs    x6, x6, x22
        sbcs    x1, x1, x23
        sbcs    x2, x2, xzr
        sbc     x11, x11, xzr
        lsl     x12, x1, #32
        extr    x13, x2, x1, #32
        adds    x14, x2, x12
        adcs    x15, x1, x13
        extr    x16, x11, x2, #32
        adcs    x2, x2, x16
        adc     x17, x11, xzr
        subs    x1, x1, x12
        sbcs    x12, x14, x13
        sub     x11, x16, x11
        sbcs    x11, x15, x11
        sbcs    x2, x2, xzr
        sbc     x13, x17, xzr
        adds    x1, x7, x1
        adcs    x7, x8, x12
        adcs    x3, x3, x11
        adcs    x2, x4, x2
        adcs    x4, x5, x13
        adcs    x5, x6, xzr
        csetm   x8, cc
        and     x9, x8, #0x00000000ffffffff
        and     x10, x8, #0xffffffff00000000
        and     x11, x8, #0xfffffffffffffffe
        adds    x1, x1, x9
        adcs    x6, x7, x10
        adcs    x3, x3, x11
        adcs    x2, x2, x8
        adcs    x4, x4, x8
        adc     x5, x5, x8
        stp     x1, x6, [x0]
        stp     x3, x2, [x0, #16]
        stp     x4, x5, [x0, #32]

// Restore registers

        CFI_STACKLOAD1Z(x25,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,64)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p384_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
