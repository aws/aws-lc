// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery square, z := (x^2 / 2^384) mod p_384
// Input x[6]; output z[6]
//
//    extern void bignum_montsqr_p384_alt(uint64_t z[static 6],
//                                        const uint64_t x[static 6]);
//
// Does z := (x^2 / 2^384) mod p_384, assuming x^2 <= 2^384 * p_384, which is
// guaranteed in particular if x < p_384 initially (the "intended" case).
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_montsqr_p384_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_montsqr_p384_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_montsqr_p384_alt)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_montsqr_p384_alt):
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,64)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)

// Main computation
//
// The full 12-word square is formed first (cross products, doubling and
// then the diagonal terms), followed by six Montgomery steps.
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
// Neoverse V2, which overlaps the first Montgomery step with the squaring
// and each step with the next, and the register allocation is arbitrary.
// Each Montgomery step starts with the lsl #32 of its bottom word. Only the
// final borrow propagation, the addition of the w * 2^384 terms and the final
// correction appear as contiguous blocks, at the end.

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x1, x7, [x1, #32]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [x0]
        stp     x4, x1, [x0, #16]
        stp     x5, x6, [x0, #32]

// Restore registers

        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,64)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_montsqr_p384_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
