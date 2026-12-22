// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery multiply, z := (x * y / 2^384) mod p_384
// Inputs x[6], y[6]; output z[6]
//
//    extern void bignum_montmul_p384_alt(uint64_t z[static 6],
//                                        const uint64_t x[static 6],
//                                        const uint64_t y[static 6]);
//
// Does z := (2^{-384} * x * y) mod p_384, assuming that the inputs x and y
// satisfy x * y <= 2^384 * p_384 (in particular this is true if we are in
// the "usual" case x < p_384 and y < p_384).
//
// Standard ARM ABI: X0 = z, X1 = x, X2 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_montmul_p384_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_montmul_p384_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_montmul_p384_alt)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_montmul_p384_alt):
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)

// Main computation
//
// The product is formed by operand scanning, one row x * y[i] at a time,
// with one Montgomery step interleaved after each row.
//
// Each Montgomery step needs no multiplications. Since -p_384^-1 == 2^32 + 1
// (mod 2^64), the multiplier for the bottom word t is w = t + (t << 32)
// (mod 2^64), and adding w * p_384 = w * 2^384 - w * c, where
// c = 2^384 - p_384 = 2^128 + 2^96 - 2^32 + 1, is done by subtracting the
// three-word value (w * c - t) / 2^64 = [w + h; l - h'] from the next three
// words, where l = t << 32, h = w >> 32 and h' = h + carry(t + l). The borrow
// out of that subtraction is deferred to the next step, and the w * 2^384
// terms are all added at the end, followed by a final conditional subtraction
// of p_384. The next bottom word is also computed directly as the low word
// of the subtraction, off the borrow chain, to shorten the critical path.
//
// The instruction order was chosen by a simple list scheduler targeting
// Neoverse V2, which overlaps the rows and the Montgomery steps considerably,
// and the register allocation is arbitrary. Each Montgomery step starts with
// the lsl #32 of its bottom word. Only the final borrow propagation, the
// addition of the w * 2^384 terms and the final correction appear as
// contiguous blocks, at the end.

        ldp     x3, x4, [x1]
        ldr     x5, [x2]
        ldr     x6, [x2, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x1, #16]
        ldp     x1, x11, [x1, #32]
        ldr     x12, [x2, #16]
        ldr     x13, [x2, #24]
        ldr     x14, [x2, #32]
        ldr     x2, [x2, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x1, x2, [x0, #32]

// Restore registers

        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_montmul_p384_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
