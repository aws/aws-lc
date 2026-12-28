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
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p384)
        .text

S2N_BN_SYMBOL(bignum_mul_p384):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

// Save more registers to play with and make room for the low half of
// the 12-word product

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)

// Copy y into a safe register to start with

        movq    %rdx, %rcx

// The 12-word product 2^384 * h + l of x and y is formed by rows
// x * y[i] using MULX, ADCX and ADOX as in bignum_mul_6_12, the low
// words l being written to the stack as they are completed and the high
// words h ending up in [%r13;%r12;%r11;%r10;%r9;%r8].
//
// The product is then reduced using the special form of p_384. Since
// p_384 = 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, we have
// 2^384 == c (mod p_384), and h * c = h + 2^128 * h + 2^64 * s - s, where
// s = 2^32 * h is a 7-word value formed with shl, shld and shr. The first
// fold computes r1 = l + h * c + 2^384 < 2^513 as e + l + h + 2^128 * h +
// 2^384 where e = 2^64 * s - s; the extra 2^384, congruent to c, makes the
// part g of r1 above 2^384 at least 1 (and at most c + 1). The second fold
// adds g * c, formed in the same way, to the low 384 bits of r1, giving r
// with c <= r < 2^384 + 2^259 and r == x + c (mod p_384). The fully reduced
// result is then r - 2^384 if r >= 2^384 and r - c otherwise, a
// subtraction of c masked by bit 384 of r, with no comparison with p_384
// needed. This works for any inputs < 2^384, whether or not they are
// reduced mod p_384. The same
// reduction code is used in bignum_mul_p384, bignum_sqr_p384,
// bignum_mul_p384_alt and bignum_sqr_p384_alt.

        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, (%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adcxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 8(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 16(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 24(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 32(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 40(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13

// Fold 1: form s = 2^32 * h in [%r14;%rsi;%rbp;%rdx;%rcx;%rbx;%rax]

        movq    %r8, %rax
        shlq    $32, %rax
        movq    %r9, %rbx
        shldq   $32, %r8, %rbx
        movq    %r10, %rcx
        shldq   $32, %r9, %rcx
        movq    %r11, %rdx
        shldq   $32, %r10, %rdx
        movq    %r12, %rbp
        shldq   $32, %r11, %rbp
        movq    %r13, %rsi
        shldq   $32, %r12, %rsi
        movq    %r13, %r14
        shrq    $32, %r14

// and e = 2^64 * s - s in [%r14;%rsi;%rbp;%rdx;%rcx;%rbx;%rax;%r15]

        xorl    %r15d, %r15d
        subq    %rax, %r15
        sbbq    %rbx, %rax
        sbbq    %rcx, %rbx
        sbbq    %rdx, %rcx
        sbbq    %rbp, %rdx
        sbbq    %rsi, %rbp
        sbbq    %r14, %rsi
        sbbq    $0, %r14

// Add l, h, 2^128 * h and 2^384, giving the 9-word r1 = l + c * h + 2^384
// in [%r8;%r14;%rsi;%rbp;%rdx;%rcx;%rbx;%rax;%r15]

        addq    (%rsp), %r15
        adcq    8(%rsp), %rax
        adcq    16(%rsp), %rbx
        adcq    24(%rsp), %rcx
        adcq    32(%rsp), %rdx
        adcq    40(%rsp), %rbp
        adcq    $1, %rsi
        adcq    $0, %r14
        addq    %r8, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %rbp
        adcq    $0, %rsi
        adcq    $0, %r14
        addq    %r8, %rbx
        adcq    %r9, %rcx
        adcq    %r10, %rdx
        adcq    %r11, %rbp
        adcq    %r12, %rsi
        adcq    %r13, %r14
        movl    $0, %r8d
        adcq    %r8, %r8

// Fold 2: with g = [%r8;%r14;%rsi] (r1 DIV 2^384, from 1 to c + 1), form
// s' = 2^32 * g in [%r11;%r10;%r9] (the top word g2 is at most 1)

        movq    %rsi, %r9
        shlq    $32, %r9
        movq    %r14, %r10
        shldq   $32, %rsi, %r10
        movq    %r8, %r11
        shldq   $32, %r14, %r11

// and e' = 2^64 * s' - s' in [%r11;%r10;%r9;%r12]

        xorl    %r12d, %r12d
        subq    %r9, %r12
        sbbq    %r10, %r9
        sbbq    %r11, %r10
        sbbq    $0, %r11

// Add g and 2^128 * g, giving g * c in [%r8;%r11;%r10;%r9;%r12]

        addq    %rsi, %r12
        adcq    %r14, %r9
        adcq    %r8, %r10
        adcq    $0, %r11
        addq    %rsi, %r10
        adcq    %r14, %r11
        adcq    $0, %r8

// Add it to r1 MOD 2^384, giving r = r1 MOD 2^384 + g * c, so
// c <= r < 2^384 + 2^259 and r == x + c (mod p_384),
// in [%r13;%rbp;%rdx;%rcx;%rbx;%rax;%r15]

        addq    %r12, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r8, %rdx
        adcq    $0, %rbp
        movl    $0, %r13d
        adcq    $-1, %r13

// Final correction: r == x + c (mod p_384) with c <= r < 2^384 + 2^259,
// so the reduced result is r - 2^384 if bit 384 of r is set, otherwise
// r - c. The mask %r13 = (bit 384 of r) - 1 is all ones iff r < 2^384,
// so subtract c AND %r13 from the low 384 bits of r.

        movq    $0xffffffff00000001, %r9
        andq    %r13, %r9
        movl    %r13d, %r10d
        movq    %r13, %r11
        negq    %r11
        subq    %r9, %r15
        sbbq    %r10, %rax
        sbbq    %r11, %rbx
        sbbq    $0, %rcx
        sbbq    $0, %rdx
        sbbq    $0, %rbp

// Store the result

        movq    %r15, (%rdi)
        movq    %rax, 8(%rdi)
        movq    %rbx, 16(%rdi)
        movq    %rcx, 24(%rdi)
        movq    %rdx, 32(%rdi)
        movq    %rbp, 40(%rdi)

// Restore registers and return

        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
