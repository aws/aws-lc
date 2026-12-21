// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for the P-521 generator
// Input scalar[9]; output res[27]
//
// extern void p521_jscalarmulbase_alt
//   (uint64_t res[static 27],const uint64_t scalar[static 9]);
//
// Given a scalar n, returns a representation of n * G where G is the
// standard generator of the NIST elliptic curve P-521. The output is in
// Jacobian form, like p521_jscalarmul_alt: the triple (x,y,z) represents the
// affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. If the result is the point at infinity (the
// scalar is a multiple of n_521) then the output has z coordinate zero.
// Any 576-bit scalar can be used.
//
// The method is the folded signed multi-comb of BoringSSL (after Mike
// Hamburg, "Fast and compact elliptic-curve cryptography", Section 3.3).
// The scalar is reduced mod n_521 to k, and folded to kf = n_521 - k if
// k > (n_521 - 1) / 2, else kf = k, the final result being negated in the
// first case; so kf < 2^520. With u = kf DIV 2 + 2^524, the odd number
// kf OR 1 is the signed-digit sum sum_{p < 525} (2 * u_p - 1) * 2^p.
// Position p = 105 * m + 15 * t + i (t < 7, i < 15) is tooth t of block m
// (m = 0..4, 7 teeth each) in round i, and the comb computes
//
//   acc := d(4,14) * G, then acc := acc + d(m,14) * G for m = 3, ..., 0
//
// and then for i = 13 down to 0
//
//   acc := 2 * acc, then acc := acc + d(m,i) * G for m = 4, 3, ..., 0
//
// where d(m,i) is the signed sum over the teeth of block m,
// sum_t (2 * u_{105m+15t+i} - 1) * 2^(105m+15t), so that acc = (kf OR 1) * G
// at the end. Then G is subtracted if kf is even, and the result negated if
// the scalar was folded. Each d(m,i) * G is a precomputed affine point (the
// digit with its top tooth +1, indexed by the other teeth) or its
// negation. Folding keeps every accumulator value distinct from the point
// added to it and from the point at infinity (as in BoringSSL), so no
// mixed addition is a doubling and the accumulator added to is never the
// point at infinity; opposite points are handled by the mixed addition.
//
// Each table lookup scans the 64 entries of a block's row in full, so the
// timing and memory access pattern do not depend on the scalar. The scan
// is interleaved with the point operation before the addition that uses
// its result: a group of four entries after each field operation of the
// local doubling (two after its first multiplication) and after each of
// the first 16 field operations of the local mixed addition; the first two
// lookups are done alone. The field multiplications and squarings are
// calls of local copies of bignum_mul_p521_alt and bignum_sqr_p521_alt.
//
// This version uses only the base x86-64 instruction set and SSE2,
// like bignum_mul_p521_alt.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmulbase_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmulbase_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmulbase_alt)
        .text
        .balign 32

// Intermediate variables on the stack: the accumulator, the selected table
// entry (the next point to add), the accumulator minus G, the scalar word w
// (9 words), the result pointer and the masks for an even and for a folded
// scalar. The offsets are written as numerals since the AWS-LC FIPS
// delocator rejects nested expressions.

#define ACC 0
#define TABENT 216
#define TMPACC 360
#define SCALARW 576
#define RES 648
#define EVENM 656
#define FOLDM 664

#define NSPACE 680

// Stable homes for the table pointer and the round counter. The local
// routines preserve %rbx, %rbp and %r12-r15.

#define tab %r12
#define iter %r13

S2N_BN_SYMBOL(p521_jscalarmulbase_alt):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version, saving
// the callee-saved registers %xmm6-xmm15 (the table scan uses %xmm0-xmm15).
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        CFI_DEC_RSP(168)
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVEU(%xmm10,64)
        CFI_STACKSAVEU(%xmm11,80)
        CFI_STACKSAVEU(%xmm12,96)
        CFI_STACKSAVEU(%xmm13,112)
        CFI_STACKSAVEU(%xmm14,128)
        CFI_STACKSAVEU(%xmm15,144)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_standard)
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOADU(%xmm10,64)
        CFI_STACKLOADU(%xmm11,80)
        CFI_STACKLOADU(%xmm12,96)
        CFI_STACKLOADU(%xmm13,112)
        CFI_STACKLOADU(%xmm14,128)
        CFI_STACKLOADU(%xmm15,144)
        CFI_INC_RSP(168)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmulbase_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_alt_standard)

Lp521_jscalarmulbase_alt_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(%r15)
        CFI_PUSH(%r14)
        CFI_PUSH(%r13)
        CFI_PUSH(%r12)
        CFI_PUSH(%rbp)
        CFI_PUSH(%rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the "res" input argument

        movq    %rdi, RES(%rsp)

// Reduce the scalar mod n_521 into the scalar word area: k = s MOD n_521

        leaq    SCALARW(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mod_n521_9_alt)

// Fold: if k > (n_521 - 1) / 2 then replace k by n_521 - k, remembering
// this in the mask foldm (the result is negated at the end). n_521 - k
// is formed in tmpacc, then selected word by word.

        movq    $0x5db7db8f489c3204, %rax
        subq    SCALARW+0(%rsp), %rax
        movq    $0x1ddae4dc44ce23d7, %rax
        sbbq    SCALARW+8(%rsp), %rax
        movq    $0xbfe600a47b84d2e8, %rax
        sbbq    SCALARW+16(%rsp), %rax
        movq    $0x28c343c1df97cb35, %rax
        sbbq    SCALARW+24(%rsp), %rax
        movq    $0xfffffffffffffffd, %rax
        sbbq    SCALARW+32(%rsp), %rax
        movq    $0xffffffffffffffff, %rax
        sbbq    SCALARW+40(%rsp), %rax
        movq    $0xffffffffffffffff, %rax
        sbbq    SCALARW+48(%rsp), %rax
        movq    $0xffffffffffffffff, %rax
        sbbq    SCALARW+56(%rsp), %rax
        movq    $0x00000000000000ff, %rax
        sbbq    SCALARW+64(%rsp), %rax
        sbbq    %rax, %rax
        movq    %rax, FOLDM(%rsp)
        movq    $0xbb6fb71e91386409, %rdx
        subq    SCALARW+0(%rsp), %rdx
        movq    %rdx, TMPACC+0(%rsp)
        movq    $0x3bb5c9b8899c47ae, %rdx
        sbbq    SCALARW+8(%rsp), %rdx
        movq    %rdx, TMPACC+8(%rsp)
        movq    $0x7fcc0148f709a5d0, %rdx
        sbbq    SCALARW+16(%rsp), %rdx
        movq    %rdx, TMPACC+16(%rsp)
        movq    $0x51868783bf2f966b, %rdx
        sbbq    SCALARW+24(%rsp), %rdx
        movq    %rdx, TMPACC+24(%rsp)
        movq    $0xfffffffffffffffa, %rdx
        sbbq    SCALARW+32(%rsp), %rdx
        movq    %rdx, TMPACC+32(%rsp)
        movq    $0xffffffffffffffff, %rdx
        sbbq    SCALARW+40(%rsp), %rdx
        movq    %rdx, TMPACC+40(%rsp)
        movq    $0xffffffffffffffff, %rdx
        sbbq    SCALARW+48(%rsp), %rdx
        movq    %rdx, TMPACC+48(%rsp)
        movq    $0xffffffffffffffff, %rdx
        sbbq    SCALARW+56(%rsp), %rdx
        movq    %rdx, TMPACC+56(%rsp)
        movq    $0x00000000000001ff, %rdx
        sbbq    SCALARW+64(%rsp), %rdx
        movq    %rdx, TMPACC+64(%rsp)
        testq   %rax, %rax
        movq    SCALARW+0(%rsp), %r8
        cmovnzq TMPACC+0(%rsp), %r8
        movq    SCALARW+8(%rsp), %r9
        cmovnzq TMPACC+8(%rsp), %r9
        movq    SCALARW+16(%rsp), %r10
        cmovnzq TMPACC+16(%rsp), %r10
        movq    SCALARW+24(%rsp), %r11
        cmovnzq TMPACC+24(%rsp), %r11
        movq    SCALARW+32(%rsp), %rbx
        cmovnzq TMPACC+32(%rsp), %rbx
        movq    SCALARW+40(%rsp), %rbp
        cmovnzq TMPACC+40(%rsp), %rbp
        movq    SCALARW+48(%rsp), %r13
        cmovnzq TMPACC+48(%rsp), %r13
        movq    SCALARW+56(%rsp), %r14
        cmovnzq TMPACC+56(%rsp), %r14
        movq    SCALARW+64(%rsp), %r15
        cmovnzq TMPACC+64(%rsp), %r15

// The mask evenm for an even folded scalar kf; the comb computes the odd
// kf OR 1 and G is subtracted at the end if kf was even

        movl    %r8d, %eax
        notl    %eax
        andl    $1, %eax
        negq    %rax
        movq    %rax, EVENM(%rsp)

// The scalar word w = u = kf DIV 2 + 2^524 (9 words), so that
// kf OR 1 = sum_{p < 525} (2 * u_p - 1) * 2^p

        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %rbx, %r11
        shrdq   $1, %rbp, %rbx
        shrdq   $1, %r13, %rbp
        shrdq   $1, %r14, %r13
        shrdq   $1, %r15, %r14
        shrq    $1, %r15
        orq     $0x1000, %r15
        movq    %r8, SCALARW+0(%rsp)
        movq    %r9, SCALARW+8(%rsp)
        movq    %r10, SCALARW+16(%rsp)
        movq    %r11, SCALARW+24(%rsp)
        movq    %rbx, SCALARW+32(%rsp)
        movq    %rbp, SCALARW+40(%rsp)
        movq    %r13, SCALARW+48(%rsp)
        movq    %r14, SCALARW+56(%rsp)
        movq    %r15, SCALARW+64(%rsp)

// Point at the table

        leaq    S2N_BN_SYMBOL(p521_jscalarmulbase_alt_table)(%rip), tab

// Round i = 14 (w = u): the accumulator starts as the entry of block 4,
// selected into it with z = 1, then block 3's entry is selected and
// added, and so on. Tooth t of block m is bit 14 + 105 * m + 15 * t of
// w in every round, as w = u * 2^(14 - i) in round i.

// Digit of block 4: teeth at bits 434, 449, ..., 524 of w
        movq    624(%rsp), %rax
        movq    632(%rsp), %rdx
        shrdq   $50, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    632(%rsp), %rax
        movq    640(%rsp), %rdx
        shrdq   $61, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        movq    tab, %rcx
        leaq    ACC(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_select)
        movq    $1,  ACC+144(%rsp)
        xorl    %eax, %eax
        movq    %rax, ACC+152(%rsp)
        movq    %rax, ACC+160(%rsp)
        movq    %rax, ACC+168(%rsp)
        movq    %rax, ACC+176(%rsp)
        movq    %rax, ACC+184(%rsp)
        movq    %rax, ACC+192(%rsp)
        movq    %rax, ACC+200(%rsp)
        movq    %rax, ACC+208(%rsp)

// Digit of block 3: teeth at bits 329, 344, ..., 419 of w
        movq    616(%rsp), %rax
        movq    624(%rsp), %rdx
        shrdq   $9, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    624(%rsp), %rax
        movq    632(%rsp), %rdx
        shrdq   $20, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        leaq    9216(tab), %rcx
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_select)

// Add the entry of block 3, selecting block 2's entry

// Digit of block 2: teeth at bits 224, 239, ..., 314 of w
        movq    600(%rsp), %rax
        movq    608(%rsp), %rdx
        shrdq   $32, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    608(%rsp), %rax
        movq    616(%rsp), %rdx
        shrdq   $43, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        leaq    18432(tab), %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Add the entry of block 2, selecting block 1's entry

// Digit of block 1: teeth at bits 119, 134, ..., 209 of w
        movq    584(%rsp), %rax
        movq    592(%rsp), %rdx
        shrdq   $55, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    600(%rsp), %rax
        movq    608(%rsp), %rdx
        shrdq   $2, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        leaq    27648(tab), %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Add the entry of block 1, selecting block 0's entry

// Digit of block 0: teeth at bits 14, 29, ..., 104 of w
        movq    576(%rsp), %rax
        movq    584(%rsp), %rdx
        shrdq   $14, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    584(%rsp), %rax
        movq    592(%rsp), %rdx
        shrdq   $25, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        leaq    36864(tab), %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Add the entry of block 0, selecting nothing

        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        movq    tab, %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Shift w left one bit for the next round

        movq    SCALARW(%rsp), %rax
        addq    %rax, %rax
        movq    %rax, SCALARW(%rsp)
        movq    SCALARW+8(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+8(%rsp)
        movq    SCALARW+16(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+16(%rsp)
        movq    SCALARW+24(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+24(%rsp)
        movq    SCALARW+32(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+32(%rsp)
        movq    SCALARW+40(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+40(%rsp)
        movq    SCALARW+48(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+48(%rsp)
        movq    SCALARW+56(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+56(%rsp)
        movq    SCALARW+64(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+64(%rsp)

// Main loop: rounds i = 13, 12, ..., 0 (iter = i + 1). Each point
// operation also selects the table entry for the next one.

        movq    $14, iter

Lp521_jscalarmulbase_alt_loop:

// Double the accumulator, selecting the entry of block 4

// Digit of block 4: teeth at bits 434, 449, ..., 524 of w
        movq    624(%rsp), %rax
        movq    632(%rsp), %rdx
        shrdq   $50, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    632(%rsp), %rax
        movq    640(%rsp), %rdx
        shrdq   $61, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        movq    tab, %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jdouble)

// Add the entry of block 4, selecting block 3's entry

// Digit of block 3: teeth at bits 329, 344, ..., 419 of w
        movq    616(%rsp), %rax
        movq    624(%rsp), %rdx
        shrdq   $9, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    624(%rsp), %rax
        movq    632(%rsp), %rdx
        shrdq   $20, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        leaq    9216(tab), %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Add the entry of block 3, selecting block 2's entry

// Digit of block 2: teeth at bits 224, 239, ..., 314 of w
        movq    600(%rsp), %rax
        movq    608(%rsp), %rdx
        shrdq   $32, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    608(%rsp), %rax
        movq    616(%rsp), %rdx
        shrdq   $43, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        leaq    18432(tab), %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Add the entry of block 2, selecting block 1's entry

// Digit of block 1: teeth at bits 119, 134, ..., 209 of w
        movq    584(%rsp), %rax
        movq    592(%rsp), %rdx
        shrdq   $55, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    600(%rsp), %rax
        movq    608(%rsp), %rdx
        shrdq   $2, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        leaq    27648(tab), %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Add the entry of block 1, selecting block 0's entry

// Digit of block 0: teeth at bits 14, 29, ..., 104 of w
        movq    576(%rsp), %rax
        movq    584(%rsp), %rdx
        shrdq   $14, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    584(%rsp), %rax
        movq    592(%rsp), %rdx
        shrdq   $25, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $6, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $6, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $63, %ecx
        leal    1(%rcx), %r8d
        leaq    36864(tab), %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Add the entry of block 0, selecting nothing

        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        movq    tab, %rcx
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Shift w left one bit for the next round

        movq    SCALARW(%rsp), %rax
        addq    %rax, %rax
        movq    %rax, SCALARW(%rsp)
        movq    SCALARW+8(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+8(%rsp)
        movq    SCALARW+16(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+16(%rsp)
        movq    SCALARW+24(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+24(%rsp)
        movq    SCALARW+32(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+32(%rsp)
        movq    SCALARW+40(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+40(%rsp)
        movq    SCALARW+48(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+48(%rsp)
        movq    SCALARW+56(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+56(%rsp)
        movq    SCALARW+64(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, SCALARW+64(%rsp)

        subq    $1, iter
        jnz     Lp521_jscalarmulbase_alt_loop

// Now the accumulator is (kf OR 1) * G. Compute it minus G in tmpacc,
// copying -G from the end of the table into tabent first

        movq    46080(tab), %rax
        movq    %rax, TABENT+0(%rsp)
        movq    46088(tab), %rax
        movq    %rax, TABENT+8(%rsp)
        movq    46096(tab), %rax
        movq    %rax, TABENT+16(%rsp)
        movq    46104(tab), %rax
        movq    %rax, TABENT+24(%rsp)
        movq    46112(tab), %rax
        movq    %rax, TABENT+32(%rsp)
        movq    46120(tab), %rax
        movq    %rax, TABENT+40(%rsp)
        movq    46128(tab), %rax
        movq    %rax, TABENT+48(%rsp)
        movq    46136(tab), %rax
        movq    %rax, TABENT+56(%rsp)
        movq    46144(tab), %rax
        movq    %rax, TABENT+64(%rsp)
        movq    46152(tab), %rax
        movq    %rax, TABENT+72(%rsp)
        movq    46160(tab), %rax
        movq    %rax, TABENT+80(%rsp)
        movq    46168(tab), %rax
        movq    %rax, TABENT+88(%rsp)
        movq    46176(tab), %rax
        movq    %rax, TABENT+96(%rsp)
        movq    46184(tab), %rax
        movq    %rax, TABENT+104(%rsp)
        movq    46192(tab), %rax
        movq    %rax, TABENT+112(%rsp)
        movq    46200(tab), %rax
        movq    %rax, TABENT+120(%rsp)
        movq    46208(tab), %rax
        movq    %rax, TABENT+128(%rsp)
        movq    46216(tab), %rax
        movq    %rax, TABENT+136(%rsp)
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        movq    tab, %rcx
        leaq    360(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_alt_p521_jmixadd)

// Take the accumulator minus G if kf was even

        movq    EVENM(%rsp), %rax
        testq   %rax, %rax
        movq    ACC+0(%rsp), %rcx
        cmovnzq TMPACC+0(%rsp), %rcx
        movq    %rcx, ACC+0(%rsp)
        movq    ACC+8(%rsp), %rdx
        cmovnzq TMPACC+8(%rsp), %rdx
        movq    %rdx, ACC+8(%rsp)
        movq    ACC+16(%rsp), %r8
        cmovnzq TMPACC+16(%rsp), %r8
        movq    %r8, ACC+16(%rsp)
        movq    ACC+24(%rsp), %r9
        cmovnzq TMPACC+24(%rsp), %r9
        movq    %r9, ACC+24(%rsp)
        movq    ACC+32(%rsp), %r10
        cmovnzq TMPACC+32(%rsp), %r10
        movq    %r10, ACC+32(%rsp)
        movq    ACC+40(%rsp), %r11
        cmovnzq TMPACC+40(%rsp), %r11
        movq    %r11, ACC+40(%rsp)
        movq    ACC+48(%rsp), %rcx
        cmovnzq TMPACC+48(%rsp), %rcx
        movq    %rcx, ACC+48(%rsp)
        movq    ACC+56(%rsp), %rdx
        cmovnzq TMPACC+56(%rsp), %rdx
        movq    %rdx, ACC+56(%rsp)
        movq    ACC+64(%rsp), %r8
        cmovnzq TMPACC+64(%rsp), %r8
        movq    %r8, ACC+64(%rsp)
        movq    ACC+72(%rsp), %r9
        cmovnzq TMPACC+72(%rsp), %r9
        movq    %r9, ACC+72(%rsp)
        movq    ACC+80(%rsp), %r10
        cmovnzq TMPACC+80(%rsp), %r10
        movq    %r10, ACC+80(%rsp)
        movq    ACC+88(%rsp), %r11
        cmovnzq TMPACC+88(%rsp), %r11
        movq    %r11, ACC+88(%rsp)
        movq    ACC+96(%rsp), %rcx
        cmovnzq TMPACC+96(%rsp), %rcx
        movq    %rcx, ACC+96(%rsp)
        movq    ACC+104(%rsp), %rdx
        cmovnzq TMPACC+104(%rsp), %rdx
        movq    %rdx, ACC+104(%rsp)
        movq    ACC+112(%rsp), %r8
        cmovnzq TMPACC+112(%rsp), %r8
        movq    %r8, ACC+112(%rsp)
        movq    ACC+120(%rsp), %r9
        cmovnzq TMPACC+120(%rsp), %r9
        movq    %r9, ACC+120(%rsp)
        movq    ACC+128(%rsp), %r10
        cmovnzq TMPACC+128(%rsp), %r10
        movq    %r10, ACC+128(%rsp)
        movq    ACC+136(%rsp), %r11
        cmovnzq TMPACC+136(%rsp), %r11
        movq    %r11, ACC+136(%rsp)
        movq    ACC+144(%rsp), %rcx
        cmovnzq TMPACC+144(%rsp), %rcx
        movq    %rcx, ACC+144(%rsp)
        movq    ACC+152(%rsp), %rdx
        cmovnzq TMPACC+152(%rsp), %rdx
        movq    %rdx, ACC+152(%rsp)
        movq    ACC+160(%rsp), %r8
        cmovnzq TMPACC+160(%rsp), %r8
        movq    %r8, ACC+160(%rsp)
        movq    ACC+168(%rsp), %r9
        cmovnzq TMPACC+168(%rsp), %r9
        movq    %r9, ACC+168(%rsp)
        movq    ACC+176(%rsp), %r10
        cmovnzq TMPACC+176(%rsp), %r10
        movq    %r10, ACC+176(%rsp)
        movq    ACC+184(%rsp), %r11
        cmovnzq TMPACC+184(%rsp), %r11
        movq    %r11, ACC+184(%rsp)
        movq    ACC+192(%rsp), %rcx
        cmovnzq TMPACC+192(%rsp), %rcx
        movq    %rcx, ACC+192(%rsp)
        movq    ACC+200(%rsp), %rdx
        cmovnzq TMPACC+200(%rsp), %rdx
        movq    %rdx, ACC+200(%rsp)
        movq    ACC+208(%rsp), %r8
        cmovnzq TMPACC+208(%rsp), %r8
        movq    %r8, ACC+208(%rsp)

// Negate the y coordinate (y := p_521 - y, the complement of y within
// 521 bits) if the scalar was folded and y is nonzero

        movq    ACC+72(%rsp), %r8
        movq    ACC+80(%rsp), %r9
        movq    ACC+88(%rsp), %r10
        movq    ACC+96(%rsp), %r11
        movq    ACC+104(%rsp), %rbx
        movq    ACC+112(%rsp), %rbp
        movq    ACC+120(%rsp), %r13
        movq    ACC+128(%rsp), %r14
        movq    ACC+136(%rsp), %r15
        movq    %r8, %rax
        orq     %r9, %rax
        orq     %r10, %rax
        orq     %r11, %rax
        orq     %rbx, %rax
        orq     %rbp, %rax
        orq     %r13, %rax
        orq     %r14, %rax
        orq     %r15, %rax
        negq    %rax
        sbbq    %rax, %rax
        andq    FOLDM(%rsp), %rax
        xorq    %rax, %r8
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rbx
        xorq    %rax, %rbp
        xorq    %rax, %r13
        xorq    %rax, %r14
        andl    $0x1ff, %eax
        xorq    %rax, %r15

// Copy the result to the output

        movq    RES(%rsp), %rdi
        movq    ACC+0(%rsp), %rax
        movq    %rax, 0(%rdi)
        movq    ACC+8(%rsp), %rax
        movq    %rax, 8(%rdi)
        movq    ACC+16(%rsp), %rax
        movq    %rax, 16(%rdi)
        movq    ACC+24(%rsp), %rax
        movq    %rax, 24(%rdi)
        movq    ACC+32(%rsp), %rax
        movq    %rax, 32(%rdi)
        movq    ACC+40(%rsp), %rax
        movq    %rax, 40(%rdi)
        movq    ACC+48(%rsp), %rax
        movq    %rax, 48(%rdi)
        movq    ACC+56(%rsp), %rax
        movq    %rax, 56(%rdi)
        movq    ACC+64(%rsp), %rax
        movq    %rax, 64(%rdi)
        movq    %r8, 72(%rdi)
        movq    %r9, 80(%rdi)
        movq    %r10, 88(%rdi)
        movq    %r11, 96(%rdi)
        movq    %rbx, 104(%rdi)
        movq    %rbp, 112(%rdi)
        movq    %r13, 120(%rdi)
        movq    %r14, 128(%rdi)
        movq    %r15, 136(%rdi)
        movq    ACC+144(%rsp), %rax
        movq    %rax, 144(%rdi)
        movq    ACC+152(%rsp), %rax
        movq    %rax, 152(%rdi)
        movq    ACC+160(%rsp), %rax
        movq    %rax, 160(%rdi)
        movq    ACC+168(%rsp), %rax
        movq    %rax, 168(%rdi)
        movq    ACC+176(%rsp), %rax
        movq    %rax, 176(%rdi)
        movq    ACC+184(%rsp), %rax
        movq    %rax, 184(%rdi)
        movq    ACC+192(%rsp), %rax
        movq    %rax, 192(%rdi)
        movq    ACC+200(%rsp), %rax
        movq    %rax, 200(%rdi)
        movq    ACC+208(%rsp), %rax
        movq    %rax, 208(%rdi)

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(%rbx)
        CFI_POP(%rbp)
        CFI_POP(%r12)
        CFI_POP(%r13)
        CFI_POP(%r14)
        CFI_POP(%r15)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p521_jscalarmulbase_alt)
#endif

// ****************************************************************************
// Local point operation: the code of p521_jdouble_alt with its field
// multiplications and squarings as calls of the local copies below (the weak forms by the full ones), and
// a group of four entries of the table scan after each of its 16 field
// operations. Arguments: %rdi = output point, %rsi = input point, %rcx = window
// (64 entries), %r8 = bf (entry bf - 1 is selected, none if bf = 0), %r9 =
// negation flag. At the end the selected entry, with its y negated
// (p_521 - y) if %r9 is nonzero, is stored at [%rdx].
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_alt_p521_jdouble)

Lp521_jscalarmulbase_alt_p521_jdouble:
        CFI_START
        CFI_DEC_RSP(32)
        movq    %rcx, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %rdx, 16(%rsp)
        movd    %r8d, %xmm15
        pshufd  $0, %xmm15, %xmm15
        movq    $0x0000000100000000, %rax
        movq    %rax, %xmm13
        pshufd  $0x44, %xmm13, %xmm13
        movq    $0x0000000200000002, %rax
        movq    %rax, %xmm9
        pshufd  $0x4e, %xmm9, %xmm9
        paddd   %xmm9, %xmm13
        movl    $1, %eax
        movd    %eax, %xmm14
        pshufd  $0, %xmm14, %xmm14
        movdqa  %xmm14, %xmm12
        paddd   %xmm12, %xmm12
        paddd   %xmm12, %xmm12
        paddd   %xmm13, %xmm14
        pxor    %xmm0, %xmm0
        pxor    %xmm1, %xmm1
        pxor    %xmm2, %xmm2
        pxor    %xmm3, %xmm3
        pxor    %xmm4, %xmm4
        pxor    %xmm5, %xmm5
        pxor    %xmm6, %xmm6
        pxor    %xmm7, %xmm7
        pxor    %xmm8, %xmm8
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(592)
        movq    %rdi, 0x240(%rsp)
        movq    %rsi, 0x248(%rsp)
// sqr_p521(z2,z_1)
        leaq    (%rsp), %rdi
        leaq    0x90(%rsi), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)
        movq    0x240(%rsp), %rdi
        movq    0x248(%rsp), %rsi
// Table scan, entries 0..3
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  0(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  16(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  32(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  48(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  64(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  80(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  96(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// add_p521(t3,y_1,z_1)
        stc
        movq    0x48(%rsi), %rax
        adcq    0x90(%rsi), %rax
        movq    0x50(%rsi), %rbx
        adcq    0x98(%rsi), %rbx
        movq    0x58(%rsi), %r8
        adcq    0xa0(%rsi), %r8
        movq    0x60(%rsi), %r9
        adcq    0xa8(%rsi), %r9
        movq    0x68(%rsi), %r10
        adcq    0xb0(%rsi), %r10
        movq    0x70(%rsi), %r11
        adcq    0xb8(%rsi), %r11
        movq    0x78(%rsi), %r12
        adcq    0xc0(%rsi), %r12
        movq    0x80(%rsi), %r13
        adcq    0xc8(%rsi), %r13
        movq    0x88(%rsi), %r14
        adcq    0xd0(%rsi), %r14
        movq    $0x200, %rdx
        andq    %r14, %rdx
        cmpq    $0x200, %rdx
        sbbq    $0x0, %rax
        movq    %rax, 0x48(%rsp)
        sbbq    $0x0, %rbx
        movq    %rbx, 0x50(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x58(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x60(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x68(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x70(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x78(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x80(%rsp)
        sbbq    %rdx, %r14
        movq    %r14, 0x88(%rsp)
// Table scan, entries 4..7
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// add_p521(t1,x_1,z2)
        stc
        movq    (%rsi), %rax
        adcq    (%rsp), %rax
        movq    0x8(%rsi), %rbx
        adcq    0x8(%rsp), %rbx
        movq    0x10(%rsi), %r8
        adcq    0x10(%rsp), %r8
        movq    0x18(%rsi), %r9
        adcq    0x18(%rsp), %r9
        movq    0x20(%rsi), %r10
        adcq    0x20(%rsp), %r10
        movq    0x28(%rsi), %r11
        adcq    0x28(%rsp), %r11
        movq    0x30(%rsi), %r12
        adcq    0x30(%rsp), %r12
        movq    0x38(%rsi), %r13
        adcq    0x38(%rsp), %r13
        movq    0x40(%rsi), %r14
        adcq    0x40(%rsp), %r14
        movq    $0x200, %rdx
        andq    %r14, %rdx
        cmpq    $0x200, %rdx
        sbbq    $0x0, %rax
        movq    %rax, 0x90(%rsp)
        sbbq    $0x0, %rbx
        movq    %rbx, 0x98(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0xa0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xa8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xb0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xb8(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0xc0(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0xc8(%rsp)
        sbbq    %rdx, %r14
        movq    %r14, 0xd0(%rsp)
// Table scan, entries 8..11
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  1440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(t2,x_1,z2)
        movq    (%rsi), %rax
        subq    (%rsp), %rax
        movq    0x8(%rsi), %rdx
        sbbq    0x8(%rsp), %rdx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rsp), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rsp), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rsp), %r11
        movq    0x30(%rsi), %r12
        sbbq    0x30(%rsp), %r12
        movq    0x38(%rsi), %r13
        sbbq    0x38(%rsp), %r13
        movq    0x40(%rsi), %r14
        sbbq    0x40(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, 0xd8(%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0xe0(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0xe8(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xf0(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xf8(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x100(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x108(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x110(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x118(%rsp)
// Table scan, entries 12..15
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sqr_p521(y2,y_1)
        leaq    0x120(%rsp), %rdi
        leaq    0x48(%rsi), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)
        movq    0x240(%rsp), %rdi
        movq    0x248(%rsp), %rsi
// Table scan, entries 16..19
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  2304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  2448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(x2p,t1,t2)
        leaq    0xd8(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x240(%rsp), %rdi
        movq    0x248(%rsp), %rsi
// Table scan, entries 20..23
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  2880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  3024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  3168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  3312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// weakmul_p521(xy2,x_1,y2)
        leaq    0x120(%rsp), %rdx
        leaq    0xd8(%rsp), %rdi
        leaq    (%rsi), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x240(%rsp), %rdi
        movq    0x248(%rsp), %rsi
// Table scan, entries 24..27
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  3456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  3600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  3744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  3888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sqr_p521(x4p,x2p)
        leaq    0x168(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)
        movq    0x240(%rsp), %rdi
        movq    0x248(%rsp), %rsi
// Table scan, entries 28..31
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  4032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  4176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  4320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  4464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sqr_p521(t4,t3)
        leaq    0x48(%rsp), %rdi
        leaq    0x48(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)
        movq    0x240(%rsp), %rdi
        movq    0x248(%rsp), %rsi
// Table scan, entries 32..35
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  4608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  4752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  4896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  5040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// cmsub_p521(d,12,xy2,9,x4p)
        movq    $9, %rcx
        movq    0x168(%rsp), %rax
        notq    %rax
        mulq    %rcx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x170(%rsp), %rax
        notq    %rax
        mulq    %rcx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x178(%rsp), %rax
        notq    %rax
        mulq    %rcx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x180(%rsp), %rax
        notq    %rax
        mulq    %rcx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x188(%rsp), %rax
        notq    %rax
        mulq    %rcx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x190(%rsp), %rax
        notq    %rax
        mulq    %rcx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    0x198(%rsp), %rax
        notq    %rax
        mulq    %rcx
        xorl    %r15d, %r15d
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0x1a0(%rsp), %rax
        notq    %rax
        mulq    %rcx
        xorl    %ebx, %ebx
        addq    %rax, %r15
        adcq    %rdx, %rbx
        movq    0x1a8(%rsp), %rax
        xorq    $0x1FF, %rax
        imulq   %rcx, %rax
        addq    %rax, %rbx
        xorl    %eax, %eax
        movl    $12, %ecx
        movq    0xd8(%rsp), %rax
        mulq    %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %rbp, %rbp
        movq    0xe0(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rbp, %rbp
        movq    0xe8(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0xf0(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0xf8(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x100(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x108(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rbx
        movq    0x118(%rsp), %rax
        imulq   %rcx, %rax
        addq    %rax, %rbx
        movq    %r9, %rax
        andq    %r10, %rax
        andq    %r11, %rax
        andq    %r12, %rax
        andq    %r13, %rax
        andq    %r14, %rax
        andq    %r15, %rax
        movq    %rbx, %rdx
        shrq    $9, %rdx
        orq     $~0x1FF, %rbx
        leaq    0x1(%rdx), %rcx
        addq    %r8, %rcx
        movl    $0, %ecx
        adcq    %rcx, %rax
        movq    %rbx, %rax
        adcq    %rcx, %rax
        adcq    %rdx, %r8
        movq    %r8, 0x168(%rsp)
        adcq    %rcx, %r9
        movq    %r9, 0x170(%rsp)
        adcq    %rcx, %r10
        movq    %r10, 0x178(%rsp)
        adcq    %rcx, %r11
        movq    %r11, 0x180(%rsp)
        adcq    %rcx, %r12
        movq    %r12, 0x188(%rsp)
        adcq    %rcx, %r13
        movq    %r13, 0x190(%rsp)
        adcq    %rcx, %r14
        movq    %r14, 0x198(%rsp)
        adcq    %rcx, %r15
        movq    %r15, 0x1a0(%rsp)
        adcq    %rcx, %rbx
        andq    $0x1FF, %rbx
        movq    %rbx, 0x1a8(%rsp)
// Table scan, entries 36..39
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  5184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  5328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  5472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  5616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(t5,t4,z2)
        movq    0x48(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x50(%rsp), %rdx
        sbbq    0x8(%rsp), %rdx
        movq    0x58(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x60(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movq    0x68(%rsp), %r10
        sbbq    0x20(%rsp), %r10
        movq    0x70(%rsp), %r11
        sbbq    0x28(%rsp), %r11
        movq    0x78(%rsp), %r12
        sbbq    0x30(%rsp), %r12
        movq    0x80(%rsp), %r13
        sbbq    0x38(%rsp), %r13
        movq    0x88(%rsp), %r14
        sbbq    0x40(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, (%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x8(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x10(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x30(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x38(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x40(%rsp)
// Table scan, entries 40..43
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  5760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  5904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  6048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  6192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sqr_p521(y4,y2)
        leaq    0x48(%rsp), %rdi
        leaq    0x120(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)
        movq    0x240(%rsp), %rdi
        movq    0x248(%rsp), %rsi
// Table scan, entries 44..47
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  6336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  6480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  6624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  6768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// weakmul_p521(dx2,d,x2p)
        leaq    0x90(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x168(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x240(%rsp), %rdi
        movq    0x248(%rsp), %rsi
// Table scan, entries 48..51
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  6912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  7056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  7200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  7344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(z_3,t5,y2)
        movq    (%rsp), %rax
        subq    0x120(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0x128(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x130(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x138(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x140(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x148(%rsp), %r11
        movq    0x30(%rsp), %r12
        sbbq    0x150(%rsp), %r12
        movq    0x38(%rsp), %r13
        sbbq    0x158(%rsp), %r13
        movq    0x40(%rsp), %r14
        sbbq    0x160(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, 0x90(%rdi)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x98(%rdi)
        sbbq    $0x0, %r8
        movq    %r8, 0xa0(%rdi)
        sbbq    $0x0, %r9
        movq    %r9, 0xa8(%rdi)
        sbbq    $0x0, %r10
        movq    %r10, 0xb0(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0xb8(%rdi)
        sbbq    $0x0, %r12
        movq    %r12, 0xc0(%rdi)
        sbbq    $0x0, %r13
        movq    %r13, 0xc8(%rdi)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0xd0(%rdi)
// Table scan, entries 52..55
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  7488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  7632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  7776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  7920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// cmsub38_p521(y_3,dx2,y4)
        movq    0x88(%rsp), %rbx
        xorq    $0x1FF, %rbx
        movq    0x80(%rsp), %r15
        notq    %r15
        shldq   $3, %r15, %rbx
        movq    0x78(%rsp), %r14
        notq    %r14
        shldq   $3, %r14, %r15
        movq    0x70(%rsp), %r13
        notq    %r13
        shldq   $3, %r13, %r14
        movq    0x68(%rsp), %r12
        notq    %r12
        shldq   $3, %r12, %r13
        movq    0x60(%rsp), %r11
        notq    %r11
        shldq   $3, %r11, %r12
        movq    0x58(%rsp), %r10
        notq    %r10
        shldq   $3, %r10, %r11
        movq    0x50(%rsp), %r9
        notq    %r9
        shldq   $3, %r9, %r10
        movq    0x48(%rsp), %r8
        notq    %r8
        shldq   $3, %r8, %r9
        shlq    $3, %r8
        movl    $3, %ecx
        movq    0x90(%rsp), %rax
        mulq    %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %rbp, %rbp
        movq    0x98(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rbp, %rbp
        movq    0xa0(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0xa8(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0xb0(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0xb8(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0xc0(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0xc8(%rsp), %rax
        mulq    %rcx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rbx
        movq    0xd0(%rsp), %rax
        imulq   %rcx, %rax
        addq    %rax, %rbx
        movq    %r9, %rax
        andq    %r10, %rax
        andq    %r11, %rax
        andq    %r12, %rax
        andq    %r13, %rax
        andq    %r14, %rax
        andq    %r15, %rax
        movq    %rbx, %rdx
        shrq    $9, %rdx
        orq     $~0x1FF, %rbx
        leaq    0x1(%rdx), %rcx
        addq    %r8, %rcx
        movl    $0, %ecx
        adcq    %rcx, %rax
        movq    %rbx, %rax
        adcq    %rcx, %rax
        adcq    %rdx, %r8
        movq    %r8, 0x48(%rdi)
        adcq    %rcx, %r9
        movq    %r9, 0x50(%rdi)
        adcq    %rcx, %r10
        movq    %r10, 0x58(%rdi)
        adcq    %rcx, %r11
        movq    %r11, 0x60(%rdi)
        adcq    %rcx, %r12
        movq    %r12, 0x68(%rdi)
        adcq    %rcx, %r13
        movq    %r13, 0x70(%rdi)
        adcq    %rcx, %r14
        movq    %r14, 0x78(%rdi)
        adcq    %rcx, %r15
        movq    %r15, 0x80(%rdi)
        adcq    %rcx, %rbx
        andq    $0x1FF, %rbx
        movq    %rbx, 0x88(%rdi)
// Table scan, entries 56..59
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  8064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  8208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  8352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  8496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// cmsub41_p521(x_3,xy2,d)
        movq    0x118(%rsp), %rbx
        movq    0x110(%rsp), %r15
        shldq   $2, %r15, %rbx
        movq    0x108(%rsp), %r14
        shldq   $2, %r14, %r15
        movq    0x100(%rsp), %r13
        shldq   $2, %r13, %r14
        movq    0xf8(%rsp), %r12
        shldq   $2, %r12, %r13
        movq    0xf0(%rsp), %r11
        shldq   $2, %r11, %r12
        movq    0xe8(%rsp), %r10
        shldq   $2, %r10, %r11
        movq    0xe0(%rsp), %r9
        shldq   $2, %r9, %r10
        movq    0xd8(%rsp), %r8
        shldq   $2, %r8, %r9
        shlq    $2, %r8
        movq    0x1a8(%rsp), %rcx
        xorq    $0x1FF, %rcx
        movq    0x168(%rsp), %rax
        notq    %rax
        addq    %rax, %r8
        movq    0x170(%rsp), %rax
        notq    %rax
        adcq    %rax, %r9
        movq    0x178(%rsp), %rax
        notq    %rax
        adcq    %rax, %r10
        movq    0x180(%rsp), %rax
        notq    %rax
        adcq    %rax, %r11
        movq    0x188(%rsp), %rax
        notq    %rax
        adcq    %rax, %r12
        movq    0x190(%rsp), %rax
        notq    %rax
        adcq    %rax, %r13
        movq    0x198(%rsp), %rax
        notq    %rax
        adcq    %rax, %r14
        movq    0x1a0(%rsp), %rax
        notq    %rax
        adcq    %rax, %r15
        adcq    %rcx, %rbx
        movq    %r9, %rax
        andq    %r10, %rax
        andq    %r11, %rax
        andq    %r12, %rax
        andq    %r13, %rax
        andq    %r14, %rax
        andq    %r15, %rax
        movq    %rbx, %rdx
        shrq    $9, %rdx
        orq     $~0x1FF, %rbx
        leaq    0x1(%rdx), %rcx
        addq    %r8, %rcx
        movl    $0, %ecx
        adcq    %rcx, %rax
        movq    %rbx, %rax
        adcq    %rcx, %rax
        adcq    %rdx, %r8
        movq    %r8, (%rdi)
        adcq    %rcx, %r9
        movq    %r9, 0x8(%rdi)
        adcq    %rcx, %r10
        movq    %r10, 0x10(%rdi)
        adcq    %rcx, %r11
        movq    %r11, 0x18(%rdi)
        adcq    %rcx, %r12
        movq    %r12, 0x20(%rdi)
        adcq    %rcx, %r13
        movq    %r13, 0x28(%rdi)
        adcq    %rcx, %r14
        movq    %r14, 0x30(%rdi)
        adcq    %rcx, %r15
        movq    %r15, 0x38(%rdi)
        adcq    %rcx, %rbx
        andq    $0x1FF, %rbx
        movq    %rbx, 0x40(%rdi)
// Table scan, entries 60..63
        movq    640(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  8640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  8784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  8928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  9008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  9024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  9040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  9056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  9072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  9088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  9104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  9120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  9136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  9152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  9168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  9184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  9200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        CFI_INC_RSP(592)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
// Store the selected entry, negating its y if required
        movq    16(%rsp), %rsi
        movdqu  %xmm0, 0(%rsi)
        movdqu  %xmm1, 16(%rsi)
        movdqu  %xmm2, 32(%rsi)
        movdqu  %xmm3, 48(%rsi)
        movdqu  %xmm4, 64(%rsi)
        movdqu  %xmm5, 80(%rsi)
        movdqu  %xmm6, 96(%rsi)
        movdqu  %xmm7, 112(%rsi)
        movdqu  %xmm8, 128(%rsi)
        movq    8(%rsp), %r11
        negq    %r11
        sbbq    %r11, %r11
        xorq    %r11, 72(%rsi)
        xorq    %r11, 80(%rsi)
        xorq    %r11, 88(%rsi)
        xorq    %r11, 96(%rsi)
        xorq    %r11, 104(%rsi)
        xorq    %r11, 112(%rsi)
        xorq    %r11, 120(%rsi)
        xorq    %r11, 128(%rsi)
        andl    $0x1ff, %r11d
        xorq    %r11, 136(%rsi)
        CFI_INC_RSP(32)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_alt_p521_jdouble)

// ****************************************************************************
// Local point operation: the code of p521_jmixadd_alt without the z_1 = 0 multiplex with its field
// multiplications and squarings as calls of the local copies below, and
// a group of four entries of the table scan after each of the first 16
// of its 18 field operations. Arguments: %rdi = output point, %rsi = input point, %rdx = affine point to add, %rcx = window
// (64 entries), %r8 = bf (entry bf - 1 is selected, none if bf = 0), %r9 =
// negation flag. At the end the selected entry, with its y negated
// (p_521 - y) if %r9 is nonzero, is stored at [%rdx] (over that point, after its use).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_alt_p521_jmixadd)

Lp521_jscalarmulbase_alt_p521_jmixadd:
        CFI_START
        CFI_DEC_RSP(32)
        movq    %rcx, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %rdx, 16(%rsp)
        movd    %r8d, %xmm15
        pshufd  $0, %xmm15, %xmm15
        movq    $0x0000000100000000, %rax
        movq    %rax, %xmm13
        pshufd  $0x44, %xmm13, %xmm13
        movq    $0x0000000200000002, %rax
        movq    %rax, %xmm9
        pshufd  $0x4e, %xmm9, %xmm9
        paddd   %xmm9, %xmm13
        movl    $1, %eax
        movd    %eax, %xmm14
        pshufd  $0, %xmm14, %xmm14
        movdqa  %xmm14, %xmm12
        paddd   %xmm12, %xmm12
        paddd   %xmm12, %xmm12
        paddd   %xmm13, %xmm14
        pxor    %xmm0, %xmm0
        pxor    %xmm1, %xmm1
        pxor    %xmm2, %xmm2
        pxor    %xmm3, %xmm3
        pxor    %xmm4, %xmm4
        pxor    %xmm5, %xmm5
        pxor    %xmm6, %xmm6
        pxor    %xmm7, %xmm7
        pxor    %xmm8, %xmm8
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(528)
        movq    %rdx, %rcx
        movq    %rdi, 0x1f8(%rsp)
        movq    %rsi, 0x200(%rsp)
        movq    %rcx, 0x208(%rsp)
// sqr_p521(zp2,z_1)
        leaq    (%rsp), %rdi
        leaq    0x90(%rsi), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 0..3
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  0(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  16(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  32(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  48(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  64(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  80(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  96(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(y2a,z_1,y_2)
        leaq    0x48(%rcx), %rdx
        leaq    0x48(%rsp), %rdi
        leaq    0x90(%rsi), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 4..7
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(x2a,zp2,x_2)
        leaq    (%rcx), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 8..11
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  1440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(y2a,zp2,y2a)
        leaq    0x48(%rsp), %rdx
        leaq    0x48(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 12..15
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(xd,x2a,x_1)
        movq    0x90(%rsp), %rax
        subq    (%rsi), %rax
        movq    0x98(%rsp), %rdx
        sbbq    0x8(%rsi), %rdx
        movq    0xa0(%rsp), %r8
        sbbq    0x10(%rsi), %r8
        movq    0xa8(%rsp), %r9
        sbbq    0x18(%rsi), %r9
        movq    0xb0(%rsp), %r10
        sbbq    0x20(%rsi), %r10
        movq    0xb8(%rsp), %r11
        sbbq    0x28(%rsi), %r11
        movq    0xc0(%rsp), %r12
        sbbq    0x30(%rsi), %r12
        movq    0xc8(%rsp), %r13
        sbbq    0x38(%rsi), %r13
        movq    0xd0(%rsp), %r14
        sbbq    0x40(%rsi), %r14
        sbbq    $0x0, %rax
        movq    %rax, 0x168(%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x170(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x178(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x180(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x188(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x190(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x198(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x1a0(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x1a8(%rsp)
// Table scan, entries 16..19
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  2304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  2448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(yd,y2a,y_1)
        movq    0x48(%rsp), %rax
        subq    0x48(%rsi), %rax
        movq    0x50(%rsp), %rdx
        sbbq    0x50(%rsi), %rdx
        movq    0x58(%rsp), %r8
        sbbq    0x58(%rsi), %r8
        movq    0x60(%rsp), %r9
        sbbq    0x60(%rsi), %r9
        movq    0x68(%rsp), %r10
        sbbq    0x68(%rsi), %r10
        movq    0x70(%rsp), %r11
        sbbq    0x70(%rsi), %r11
        movq    0x78(%rsp), %r12
        sbbq    0x78(%rsi), %r12
        movq    0x80(%rsp), %r13
        sbbq    0x80(%rsi), %r13
        movq    0x88(%rsp), %r14
        sbbq    0x88(%rsi), %r14
        sbbq    $0x0, %rax
        movq    %rax, 0x48(%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x50(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x58(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x60(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x68(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x70(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x78(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x80(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x88(%rsp)
// Table scan, entries 20..23
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  2880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  3024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  3168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  3312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sqr_p521(zz,xd)
        leaq    0xd8(%rsp), %rdi
        leaq    0x168(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 24..27
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  3456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  3600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  3744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  3888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sqr_p521(ww,yd)
        leaq    (%rsp), %rdi
        leaq    0x48(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 28..31
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  4032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  4176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  4320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  4464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(zzx1,zz,x_1)
        leaq    (%rsi), %rdx
        leaq    0x120(%rsp), %rdi
        leaq    0xd8(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 32..35
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  4608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  4752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  4896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  5040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(zzx2,zz,x2a)
        leaq    0x90(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0xd8(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 36..39
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  5184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  5328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  5472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  5616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(resx,ww,zzx1)
        movq    (%rsp), %rax
        subq    0x120(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0x128(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x130(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x138(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x140(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x148(%rsp), %r11
        movq    0x30(%rsp), %r12
        sbbq    0x150(%rsp), %r12
        movq    0x38(%rsp), %r13
        sbbq    0x158(%rsp), %r13
        movq    0x40(%rsp), %r14
        sbbq    0x160(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, (%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x8(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x10(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x30(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x38(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x40(%rsp)
// Table scan, entries 40..43
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  5760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  5904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  6048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  6192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(t1,zzx2,zzx1)
        movq    0x90(%rsp), %rax
        subq    0x120(%rsp), %rax
        movq    0x98(%rsp), %rdx
        sbbq    0x128(%rsp), %rdx
        movq    0xa0(%rsp), %r8
        sbbq    0x130(%rsp), %r8
        movq    0xa8(%rsp), %r9
        sbbq    0x138(%rsp), %r9
        movq    0xb0(%rsp), %r10
        sbbq    0x140(%rsp), %r10
        movq    0xb8(%rsp), %r11
        sbbq    0x148(%rsp), %r11
        movq    0xc0(%rsp), %r12
        sbbq    0x150(%rsp), %r12
        movq    0xc8(%rsp), %r13
        sbbq    0x158(%rsp), %r13
        movq    0xd0(%rsp), %r14
        sbbq    0x160(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, 0xd8(%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0xe0(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0xe8(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xf0(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xf8(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x100(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x108(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x110(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x118(%rsp)
// Table scan, entries 44..47
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  6336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  6480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  6624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  6768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(resz,xd,z_1)
        leaq    0x90(%rsi), %rdx
        leaq    0x168(%rsp), %rdi
        leaq    0x168(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 48..51
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  6912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  7056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  7200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  7344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(resx,resx,zzx2)
        movq    (%rsp), %rax
        subq    0x90(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0x98(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0xa0(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0xa8(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0xb0(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0xb8(%rsp), %r11
        movq    0x30(%rsp), %r12
        sbbq    0xc0(%rsp), %r12
        movq    0x38(%rsp), %r13
        sbbq    0xc8(%rsp), %r13
        movq    0x40(%rsp), %r14
        sbbq    0xd0(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, (%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x8(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x10(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x30(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x38(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x40(%rsp)
// Table scan, entries 52..55
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  7488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  7632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  7776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  7920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// sub_p521(t2,zzx1,resx)
        movq    0x120(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x128(%rsp), %rdx
        sbbq    0x8(%rsp), %rdx
        movq    0x130(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x138(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movq    0x140(%rsp), %r10
        sbbq    0x20(%rsp), %r10
        movq    0x148(%rsp), %r11
        sbbq    0x28(%rsp), %r11
        movq    0x150(%rsp), %r12
        sbbq    0x30(%rsp), %r12
        movq    0x158(%rsp), %r13
        sbbq    0x38(%rsp), %r13
        movq    0x160(%rsp), %r14
        sbbq    0x40(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, 0x120(%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x128(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x130(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x138(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x140(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x148(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x150(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x158(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x160(%rsp)
// Table scan, entries 56..59
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  8064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  8208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  8352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  8496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(t1,t1,y_1)
        leaq    0x48(%rsi), %rdx
        leaq    0xd8(%rsp), %rdi
        leaq    0xd8(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// Table scan, entries 60..63
        movq    576(%rsp), %rax
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  8640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  8784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  8928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  9008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  9024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  9040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  9056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  9072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  9088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  9104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  9120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  9136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  9152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  9168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  9184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  9200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// mul_p521(t2,yd,t2)
        leaq    0x120(%rsp), %rdx
        leaq    0x120(%rsp), %rdi
        leaq    0x48(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
// sub_p521(resy,t2,t1)
        movq    0x120(%rsp), %rax
        subq    0xd8(%rsp), %rax
        movq    0x128(%rsp), %rdx
        sbbq    0xe0(%rsp), %rdx
        movq    0x130(%rsp), %r8
        sbbq    0xe8(%rsp), %r8
        movq    0x138(%rsp), %r9
        sbbq    0xf0(%rsp), %r9
        movq    0x140(%rsp), %r10
        sbbq    0xf8(%rsp), %r10
        movq    0x148(%rsp), %r11
        sbbq    0x100(%rsp), %r11
        movq    0x150(%rsp), %r12
        sbbq    0x108(%rsp), %r12
        movq    0x158(%rsp), %r13
        sbbq    0x110(%rsp), %r13
        movq    0x160(%rsp), %r14
        sbbq    0x118(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, 0x120(%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x128(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x130(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x138(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x140(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x148(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x150(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x158(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x160(%rsp)
        movq    (%rsp), %rax
        movq    %rax, (%rdi)
        movq    0x8(%rsp), %rax
        movq    %rax, 0x8(%rdi)
        movq    0x10(%rsp), %rax
        movq    %rax, 0x10(%rdi)
        movq    0x18(%rsp), %rax
        movq    %rax, 0x18(%rdi)
        movq    0x20(%rsp), %rax
        movq    %rax, 0x20(%rdi)
        movq    0x28(%rsp), %rax
        movq    %rax, 0x28(%rdi)
        movq    0x30(%rsp), %rax
        movq    %rax, 0x30(%rdi)
        movq    0x38(%rsp), %rax
        movq    %rax, 0x38(%rdi)
        movq    0x40(%rsp), %rax
        movq    %rax, 0x40(%rdi)
        movq    0x120(%rsp), %rax
        movq    %rax, 0x48(%rdi)
        movq    0x128(%rsp), %rax
        movq    %rax, 0x50(%rdi)
        movq    0x130(%rsp), %rax
        movq    %rax, 0x58(%rdi)
        movq    0x138(%rsp), %rax
        movq    %rax, 0x60(%rdi)
        movq    0x140(%rsp), %rax
        movq    %rax, 0x68(%rdi)
        movq    0x148(%rsp), %rax
        movq    %rax, 0x70(%rdi)
        movq    0x150(%rsp), %rax
        movq    %rax, 0x78(%rdi)
        movq    0x158(%rsp), %rax
        movq    %rax, 0x80(%rdi)
        movq    0x160(%rsp), %rax
        movq    %rax, 0x88(%rdi)
        movq    0x168(%rsp), %rax
        movq    %rax, 0x90(%rdi)
        movq    0x170(%rsp), %rax
        movq    %rax, 0x98(%rdi)
        movq    0x178(%rsp), %rax
        movq    %rax, 0xa0(%rdi)
        movq    0x180(%rsp), %rax
        movq    %rax, 0xa8(%rdi)
        movq    0x188(%rsp), %rax
        movq    %rax, 0xb0(%rdi)
        movq    0x190(%rsp), %rax
        movq    %rax, 0xb8(%rdi)
        movq    0x198(%rsp), %rax
        movq    %rax, 0xc0(%rdi)
        movq    0x1a0(%rsp), %rax
        movq    %rax, 0xc8(%rdi)
        movq    0x1a8(%rsp), %rax
        movq    %rax, 0xd0(%rdi)
        CFI_INC_RSP(528)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
// Store the selected entry, negating its y if required
        movq    16(%rsp), %rsi
        movdqu  %xmm0, 0(%rsi)
        movdqu  %xmm1, 16(%rsi)
        movdqu  %xmm2, 32(%rsi)
        movdqu  %xmm3, 48(%rsi)
        movdqu  %xmm4, 64(%rsi)
        movdqu  %xmm5, 80(%rsi)
        movdqu  %xmm6, 96(%rsi)
        movdqu  %xmm7, 112(%rsi)
        movdqu  %xmm8, 128(%rsi)
        movq    8(%rsp), %r11
        negq    %r11
        sbbq    %r11, %r11
        xorq    %r11, 72(%rsi)
        xorq    %r11, 80(%rsi)
        xorq    %r11, 88(%rsi)
        xorq    %r11, 96(%rsi)
        xorq    %r11, 104(%rsi)
        xorq    %r11, 112(%rsi)
        xorq    %r11, 120(%rsi)
        xorq    %r11, 128(%rsi)
        andl    $0x1ff, %r11d
        xorq    %r11, 136(%rsi)
        CFI_INC_RSP(32)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_alt_p521_jmixadd)

// ****************************************************************************
// Local selection: the scan of a 64-entry window [%rcx], selecting entry
// %r8 - 1 (none if %r8 = 0), stored at [%rdx] with its y negated if %r9 is
// nonzero, exactly as in the point operations above.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_alt_select)

Lp521_jscalarmulbase_alt_select:
        CFI_START
        movd    %r8d, %xmm15
        pshufd  $0, %xmm15, %xmm15
        movq    $0x0000000100000000, %rax
        movq    %rax, %xmm13
        pshufd  $0x44, %xmm13, %xmm13
        movq    $0x0000000200000002, %rax
        movq    %rax, %xmm9
        pshufd  $0x4e, %xmm9, %xmm9
        paddd   %xmm9, %xmm13
        movl    $1, %eax
        movd    %eax, %xmm14
        pshufd  $0, %xmm14, %xmm14
        movdqa  %xmm14, %xmm12
        paddd   %xmm12, %xmm12
        paddd   %xmm12, %xmm12
        paddd   %xmm13, %xmm14
        pxor    %xmm0, %xmm0
        pxor    %xmm1, %xmm1
        pxor    %xmm2, %xmm2
        pxor    %xmm3, %xmm3
        pxor    %xmm4, %xmm4
        pxor    %xmm5, %xmm5
        pxor    %xmm6, %xmm6
        pxor    %xmm7, %xmm7
        pxor    %xmm8, %xmm8
        movq    %rcx, %rax
// Table scan, entries 0..3
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  0(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  16(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  32(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  48(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  64(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  80(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  96(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 4..7
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 8..11
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  1440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 12..15
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  1856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  1968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  1984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 16..19
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  2304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  2448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  2864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 20..23
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  2880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  2976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  2992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  3024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  3168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  3312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 24..27
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  3456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  3600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  3744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  3856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  3872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  3888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  3984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 28..31
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  4032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  4176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  4320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  4464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 32..35
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  4608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  4752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  4864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  4880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  4896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  4992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  5040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 36..39
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  5184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  5328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  5472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  5616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 40..43
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  5760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  5856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  5872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  5888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  5904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  6048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  6192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 44..47
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  6336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  6480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  6624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  6768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  6864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  6880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  6896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 48..51
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  6912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  6928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  6944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  7056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  7200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7216(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7232(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  7344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7472(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 52..55
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  7488(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7504(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7520(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  7632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7760(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  7776(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7792(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7808(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  7856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  7872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  7888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  7904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  7920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  7936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  7952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  7968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  7984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8048(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 56..59
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  8064(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8080(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8096(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  8208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8320(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8336(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  8352(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8368(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  8496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8608(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8624(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Table scan, entries 60..63
        movdqa  %xmm15, %xmm9
        pcmpgtd %xmm13, %xmm9
        movdqa  %xmm15, %xmm10
        pcmpgtd %xmm14, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm12, %xmm13
        paddd   %xmm12, %xmm14
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  8640(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8656(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  8784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  8864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  8880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  8896(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  8912(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  8928(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  8944(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  8960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  8976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  8992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  9008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  9024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  9040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  9056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  9072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  9088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  9104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  9120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  9136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  9152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movdqu  9168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm6
        movdqu  9184(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm7
        movdqu  9200(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm8
// Store the selected entry, negating its y if required
        movq    %rdx, %rsi
        movdqu  %xmm0, 0(%rsi)
        movdqu  %xmm1, 16(%rsi)
        movdqu  %xmm2, 32(%rsi)
        movdqu  %xmm3, 48(%rsi)
        movdqu  %xmm4, 64(%rsi)
        movdqu  %xmm5, 80(%rsi)
        movdqu  %xmm6, 96(%rsi)
        movdqu  %xmm7, 112(%rsi)
        movdqu  %xmm8, 128(%rsi)
        movq    %r9, %r11
        negq    %r11
        sbbq    %r11, %r11
        xorq    %r11, 72(%rsi)
        xorq    %r11, 80(%rsi)
        xorq    %r11, 88(%rsi)
        xorq    %r11, 96(%rsi)
        xorq    %r11, 104(%rsi)
        xorq    %r11, 112(%rsi)
        xorq    %r11, 120(%rsi)
        xorq    %r11, 128(%rsi)
        andl    $0x1ff, %r11d
        xorq    %r11, 136(%rsi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_alt_select)

// ****************************************************************************
// Local copies of bignum_mul_p521_alt, bignum_sqr_p521_alt and
// bignum_mod_n521_9_alt
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)

Lp521_jscalarmulbase_alt_bignum_mul_p521_alt:
        CFI_START
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(72)
        movq    %rdx, %rcx
        movq    (%rsi), %rax
        mulq     (%rcx)
        movq    %rax, (%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    (%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x8(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    %r9, 0x8(%rsp)
        xorq    %r12, %r12
        movq    (%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x8(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x10(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    %r10, 0x10(%rsp)
        xorq    %r13, %r13
        movq    (%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x8(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x10(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x18(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    %r11, 0x18(%rsp)
        xorq    %r14, %r14
        movq    (%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x8(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x10(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x18(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x20(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    %r12, 0x20(%rsp)
        xorq    %r15, %r15
        movq    (%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x8(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x10(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x18(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x20(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x28(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    %r13, 0x28(%rsp)
        xorq    %r8, %r8
        movq    (%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        movq    0x8(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x10(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x18(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x20(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x28(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x30(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    %r14, 0x30(%rsp)
        xorq    %r9, %r9
        movq    (%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    %r9, %r9
        movq    0x8(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x10(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x18(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x20(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x28(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x30(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x38(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    %r15, 0x38(%rsp)
        xorq    %r10, %r10
        movq    (%rsi), %rax
        mulq     0x40(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %r10, %r10
        movq    0x8(%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x10(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x18(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x20(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x28(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x30(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x38(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x40(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    %r8, 0x40(%rsp)
        xorq    %r11, %r11
        movq    0x8(%rsi), %rax
        mulq     0x40(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    0x10(%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x18(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x20(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x28(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x30(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x38(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x40(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        xorq    %r12, %r12
        movq    0x10(%rsi), %rax
        mulq     0x40(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x18(%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x20(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x28(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x30(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x38(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x40(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        xorq    %r13, %r13
        movq    0x18(%rsi), %rax
        mulq     0x40(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x20(%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x28(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x30(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x38(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x40(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        xorq    %r14, %r14
        movq    0x20(%rsi), %rax
        mulq     0x40(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x28(%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x30(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x38(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x40(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        xorq    %r15, %r15
        movq    0x28(%rsi), %rax
        mulq     0x40(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x30(%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x38(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x40(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        xorq    %r8, %r8
        movq    0x30(%rsi), %rax
        mulq     0x40(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        movq    0x38(%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x40(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x38(%rsi), %rax
        mulq     0x40(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x40(%rsi), %rax
        mulq     0x38(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x40(%rsi), %rax
        imulq   0x40(%rcx), %rax
        addq    %r8, %rax
        movq    0x40(%rsp), %r8
        movq    %r8, %rdx
        andq    $0x1FF, %rdx
        shrdq   $9, %r9, %r8
        shrdq   $9, %r10, %r9
        shrdq   $9, %r11, %r10
        shrdq   $9, %r12, %r11
        shrdq   $9, %r13, %r12
        shrdq   $9, %r14, %r13
        shrdq   $9, %r15, %r14
        shrdq   $9, %rax, %r15
        shrq    $9, %rax
        addq    %rax, %rdx
        stc
        adcq    (%rsp), %r8
        adcq    0x8(%rsp), %r9
        adcq    0x10(%rsp), %r10
        adcq    0x18(%rsp), %r11
        adcq    0x20(%rsp), %r12
        adcq    0x28(%rsp), %r13
        adcq    0x30(%rsp), %r14
        adcq    0x38(%rsp), %r15
        adcq    $~0x1FF, %rdx
        cmc
        sbbq    $0, %r8
        movq    %r8, (%rdi)
        sbbq    $0, %r9
        movq    %r9, 0x8(%rdi)
        sbbq    $0, %r10
        movq    %r10, 0x10(%rdi)
        sbbq    $0, %r11
        movq    %r11, 0x18(%rdi)
        sbbq    $0, %r12
        movq    %r12, 0x20(%rdi)
        sbbq    $0, %r13
        movq    %r13, 0x28(%rdi)
        sbbq    $0, %r14
        movq    %r14, 0x30(%rdi)
        sbbq    $0, %r15
        movq    %r15, 0x38(%rdi)
        sbbq    $0, %rdx
        andq    $0x1FF, %rdx
        movq    %rdx, 0x40(%rdi)
        CFI_INC_RSP(72)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_alt_bignum_mul_p521_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)

Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(72)
        movq    (%rsi), %rax
        mulq    %rax
        movq    %rax, (%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    (%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0, %r11
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    %r9, 0x8(%rsp)
        xorq    %r12, %r12
        movq    0x8(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    (%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0, %r12
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    %r10, 0x10(%rsp)
        movq    (%rsi), %rax
        mulq     0x18(%rsi)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x8(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0, %r13
        movq    %r11, 0x18(%rsp)
        movq    (%rsi), %rax
        mulq     0x20(%rsi)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x8(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0, %r14
        movq    0x10(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    %r12, 0x20(%rsp)
        movq    (%rsi), %rax
        mulq     0x28(%rsi)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x8(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r15
        movq    0x10(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0, %r15
        movq    %r13, 0x28(%rsp)
        movq    (%rsi), %rax
        mulq     0x30(%rsi)
        xorq    %r8, %r8
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x8(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r8
        movq    0x10(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r8
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r8, %r8
        addq    %rbx, %r14
        adcq    %rcx, %r15
        adcq    $0, %r8
        movq    0x18(%rsi), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    %r14, 0x30(%rsp)
        movq    (%rsi), %rax
        mulq     0x38(%rsi)
        xorq    %r9, %r9
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x8(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r9
        movq    0x10(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r9
        movq    0x18(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r9
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r9, %r9
        addq    %rbx, %r15
        adcq    %rcx, %r8
        adcq    $0, %r9
        movq    %r15, 0x38(%rsp)
        movq    (%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r10, %r10
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x8(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r10
        movq    0x10(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r10
        movq    0x18(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r10
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r10, %r10
        addq    %rbx, %r8
        adcq    %rcx, %r9
        adcq    $0, %r10
        movq    0x20(%rsi), %rax
        mulq    %rax
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    %r8, 0x40(%rsp)
        movq    0x8(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r11, %r11
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x10(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r11
        movq    0x18(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r11
        movq    0x20(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r11
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r11, %r11
        addq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    $0, %r11
        movq    0x10(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r12, %r12
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x18(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r12
        movq    0x20(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r12
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r12, %r12
        addq    %rbx, %r10
        adcq    %rcx, %r11
        adcq    $0, %r12
        movq    0x28(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x18(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x20(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r13
        movq    0x28(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0, %r13
        movq    0x20(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x28(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0, %r14
        movq    0x30(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x28(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x30(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0, %r15
        xorq    %r8, %r8
        movq    0x38(%rsi), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x30(%rsi), %rax
        mulq     0x40(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0, %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %r8
        movq    0x38(%rsi), %rax
        mulq     0x40(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x40(%rsi), %rax
        imulq   %rax, %rax
        addq    %r8, %rax
        movq    0x40(%rsp), %r8
        movq    %r8, %rdx
        andq    $0x1FF, %rdx
        shrdq   $9, %r9, %r8
        shrdq   $9, %r10, %r9
        shrdq   $9, %r11, %r10
        shrdq   $9, %r12, %r11
        shrdq   $9, %r13, %r12
        shrdq   $9, %r14, %r13
        shrdq   $9, %r15, %r14
        shrdq   $9, %rax, %r15
        shrq    $9, %rax
        addq    %rax, %rdx
        stc
        adcq    (%rsp), %r8
        adcq    0x8(%rsp), %r9
        adcq    0x10(%rsp), %r10
        adcq    0x18(%rsp), %r11
        adcq    0x20(%rsp), %r12
        adcq    0x28(%rsp), %r13
        adcq    0x30(%rsp), %r14
        adcq    0x38(%rsp), %r15
        adcq    $~0x1FF, %rdx
        cmc
        sbbq    $0, %r8
        movq    %r8, (%rdi)
        sbbq    $0, %r9
        movq    %r9, 0x8(%rdi)
        sbbq    $0, %r10
        movq    %r10, 0x10(%rdi)
        sbbq    $0, %r11
        movq    %r11, 0x18(%rdi)
        sbbq    $0, %r12
        movq    %r12, 0x20(%rdi)
        sbbq    $0, %r13
        movq    %r13, 0x28(%rdi)
        sbbq    $0, %r14
        movq    %r14, 0x30(%rdi)
        sbbq    $0, %r15
        movq    %r15, 0x38(%rdi)
        sbbq    $0, %rdx
        andq    $0x1FF, %rdx
        movq    %rdx, 0x40(%rdi)
        CFI_INC_RSP(72)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_alt_bignum_sqr_p521_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_alt_bignum_mod_n521_9_alt)

Lp521_jscalarmulbase_alt_bignum_mod_n521_9_alt:
        CFI_START
        movq    0x40(%rsi), %rcx
        movq    $~0x1FF, %rax
        orq     %rcx, %rax
        movq    %rax, 0x40(%rdi)
        shrq    $9, %rcx
        addq    $1, %rcx
        movq    $0x449048e16ec79bf7, %rax
        mulq    %rcx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    $0xc44a36477663b851, %rax
        mulq    %rcx
        xorq    %r10, %r10
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    $0x8033feb708f65a2f, %rax
        mulq    %rcx
        xorq    %r11, %r11
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    $0xae79787c40d06994, %rax
        mulq    %rcx
        imulq   $5, %rcx
        addq    %rax, %r11
        adcq    %rdx, %rcx
        sbbq    %rdx, %rdx
        negq    %rdx
        xorl    %eax, %eax
        addq    (%rsi), %r8
        movq    %r8, (%rdi)
        adcq    0x8(%rsi), %r9
        movq    %r9, 0x8(%rdi)
        adcq    0x10(%rsi), %r10
        movq    %r10, 0x10(%rdi)
        adcq    0x18(%rsi), %r11
        movq    %r11, 0x18(%rdi)
        adcq    0x20(%rsi), %rcx
        movq    %rcx, 0x20(%rdi)
        adcq    0x28(%rsi), %rdx
        movq    %rdx, 0x28(%rdi)
        movq    0x30(%rsi), %rdx
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        movq    0x38(%rsi), %rdx
        adcq    %rax, %rdx
        movq    %rdx, 0x38(%rdi)
        movq    0x40(%rdi), %rcx
        adcq    %rax, %rcx
        cmc
        sbbq    %rdx, %rdx
        movq    $0x449048e16ec79bf7, %r8
        andq    %rdx, %r8
        movq    $0xc44a36477663b851, %r9
        andq    %rdx, %r9
        movq    $0x8033feb708f65a2f, %r10
        andq    %rdx, %r10
        movq    $0xae79787c40d06994, %r11
        andq    %rdx, %r11
        andq    $5, %rdx
        subq    %r8, (%rdi)
        sbbq    %r9, 0x8(%rdi)
        sbbq    %r10, 0x10(%rdi)
        sbbq    %r11, 0x18(%rdi)
        sbbq    %rdx, 0x20(%rdi)
        sbbq    %rax, 0x28(%rdi)
        sbbq    %rax, 0x30(%rdi)
        sbbq    %rax, 0x38(%rdi)
        sbbl    %eax, %ecx
        andl    $0x1FF, %ecx
        movq    %rcx, 0x40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_alt_bignum_mod_n521_9_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): 320 affine points 2^(105 * m) * c * G
// in plain form (x then y, 9 little-endian words each), in the order of
// use: the 64 entries of each block m = 4, 3, 2, 1, 0, followed by -G (for
// the final correction), 46224 bytes in all. Entry idx of block m has
// c = 2^90 + sum_{t < 6} (2 * bit t of idx - 1) * 2^(15 * t).
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p521_jscalarmulbase_alt_table), %object
.size S2N_BN_SYMBOL(p521_jscalarmulbase_alt_table), 46224
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

        .balign 64
S2N_BN_SYMBOL(p521_jscalarmulbase_alt_table):

// Block 4: 64 entries
        .quad   0xd1717208ff1debe2, 0x7e94096da12e6bf8, 0x647338deb5ae482b
        .quad   0xd1ac569d4f87624c, 0x15593f308d9bb215, 0x80987dd3b53a68be
        .quad   0x3303108980654445, 0x89c6d2e0e37d0522, 0x00000000000001f8
        .quad   0x47aaaa4e1e7d37a7, 0x65904af6f1aae6af, 0x8e715f6b7134f4ad
        .quad   0x421435f3b54c69ed, 0x209e3f618824ba05, 0xfc43321d34f7e959
        .quad   0x5da606c5b2696492, 0xb99b1301ba6402e7, 0x000000000000006f
        .quad   0x0fee98c19f0c44ea, 0xe0c332f9f35033ca, 0x9c5cd7a03aa2334d
        .quad   0xce3ebdac782996da, 0xcb4fd73a3f47b69b, 0x02f7168a7d39bf57
        .quad   0x4b305dd482aacb40, 0xf24ad3e87e0bd69c, 0x0000000000000126
        .quad   0x20af4fe9aa49dc07, 0x7e82efd71ae9f048, 0xb1f77feb506c9fa1
        .quad   0xad372c3eaf68486c, 0xce9bb70d9ffac4db, 0x3ce51a3011b578ac
        .quad   0xfbf1ef47445cd6a4, 0xbe9e06cd39ee96e4, 0x00000000000001b1
        .quad   0x7b3de64c9390f97d, 0x14d1cace39a38f5e, 0x469bd531c7178246
        .quad   0x8e60eaa13c36fcaa, 0x5a86ad5ffd5dd45d, 0x43eaf3df04ea8ee7
        .quad   0x68405efa4b16811e, 0x39671248e94a3aaa, 0x000000000000013a
        .quad   0x71d6d6012e8640b3, 0x3ed85aae43ee73a5, 0xa405c1c987885b60
        .quad   0x457caaad3d0907c3, 0xe530290b1d72e59f, 0x13652f770feee29c
        .quad   0xc8e9ea9dd0b46255, 0xf2e65b535112967e, 0x00000000000001c5
        .quad   0x9b80852ef0af19b8, 0x1406e5e506c4db12, 0xf81fd546ce4cdedc
        .quad   0xa63ec224f741a192, 0x44fa5c3d8fb443c9, 0x3872e668c19897e4
        .quad   0xf26cde04f3aaad47, 0x4a559be393e20a71, 0x00000000000001b5
        .quad   0x7a1ee8bed7740afc, 0x324e397d93b062b7, 0xe130397d9d4b88fc
        .quad   0x4b5f98ff30b2f252, 0x8eb550337530fc95, 0xf40f07549eea1630
        .quad   0x738b0dd767526fb5, 0x78fffdbe8c7bde53, 0x000000000000007a
        .quad   0xd490f7f012ce19b6, 0x686e4dda429dac07, 0xcfbea5554dca42b7
        .quad   0x3f74623eb6e1e416, 0x2e9ef36032d03384, 0xec716fa43e2213a6
        .quad   0xc491c55f1bc6a1b7, 0x126fbe45f8e88dd9, 0x000000000000003e
        .quad   0x4c1d0a9dc0e94905, 0x9bab451fdb17dfa1, 0x876998635a01b210
        .quad   0x8b453006ad049aca, 0x80cc3602145aca6c, 0x2af2345bb088312a
        .quad   0x22204e51f15bf080, 0xa652c7ba1b1c4b0a, 0x00000000000000fd
        .quad   0xe8ab13d1d522721b, 0x72183e767c12eced, 0xd257a299d720692d
        .quad   0x4c8a2c06ce70fa56, 0x7e34e42ab957b4f7, 0x601ffbb3e8215fb0
        .quad   0x11c49f0c40893ce4, 0x5b1582b1c62a9771, 0x0000000000000024
        .quad   0x0a778f96b2c44330, 0x0f69489f29ac8f2f, 0xf2b105a99f69d881
        .quad   0x91bc74b687651aa4, 0xa5f11fda4fbee474, 0x13129f657cc9cf82
        .quad   0xad404de96f026894, 0xe7c413ac34de5635, 0x0000000000000183
        .quad   0x8a6929336e29e60f, 0x98fd0bdc7b98d6f9, 0x20081681ffca5db3
        .quad   0xa71a49d757c63d3a, 0xd8385788f8b14ec6, 0x1c3019bb826686c9
        .quad   0x9f86a5b714264184, 0xc2c3d28b3cb6ba5c, 0x0000000000000194
        .quad   0x6bba52ba9b5cf747, 0xaa9f7ca0a65a5a5d, 0x9efef007060781ec
        .quad   0xa225d1fd469beba1, 0xba6b4848ccbf0365, 0x512f3f1713be0714
        .quad   0x8312841f4aba3969, 0x96dfbf4ddf183b93, 0x00000000000001a0
        .quad   0x0f2d71028b0ae403, 0x4b8606acd6de0226, 0x1a0c229b6da7bfcb
        .quad   0x862e54795b764746, 0x8f5db29d7400ba48, 0x23a01a86c4ed3025
        .quad   0xe841bee91f1e1197, 0x3ed64992afa4f622, 0x000000000000011c
        .quad   0x6ee8ed81e70bf030, 0x650748e8e77011b9, 0x67a1a91e9494541f
        .quad   0x37d42c69ce3341d1, 0x04601cc352c9b351, 0xcae8dd7758e9df9f
        .quad   0x69b68d3844ff539e, 0x31ebffd4aeb3f3e6, 0x00000000000001c7
        .quad   0x334600c42c489dd1, 0x9ce0675044e095f2, 0x80c453143644eb68
        .quad   0x2f017c88b9a5d9c4, 0xc00c8a5170840472, 0xb315e3f100d7550b
        .quad   0xb066794a432bb271, 0xf852a0aee4766917, 0x000000000000004a
        .quad   0x99c03b5d6170e835, 0x0d16e265a6580990, 0x9959d32fa8c0263c
        .quad   0xc7e07a092ff41289, 0x7754fa816140f264, 0x95a72d2a8889cc9e
        .quad   0x6e9b2c850aad71df, 0x82f2e2aa4ef308ca, 0x00000000000001e5
        .quad   0xbd958dd5292af6d6, 0x8b6b705a48f3b2c9, 0x6a3cf79dc329b5c6
        .quad   0xa19f1ec2cdb2457a, 0x26aedcc6313ceb55, 0x5c9c5090c2bbb11a
        .quad   0x79df486c66bf15d7, 0x1f719cb6a50b3258, 0x000000000000001f
        .quad   0xcf171c2513c6c54c, 0xe9ea59c949d2598a, 0x0a1c0008b8a2b756
        .quad   0x0413075151019502, 0x151ac77245a7a5ee, 0xb956613e0757e7d1
        .quad   0x1e6074e2e56570fb, 0xa439f67b0c4dfa7a, 0x0000000000000083
        .quad   0x15d1c6abccf6272f, 0x3234f40b409771a8, 0xc0f742c8a7384165
        .quad   0x71d648737a51b3bd, 0x50a8485980e2f948, 0x4a73ef743b327e59
        .quad   0xd95691d3b150cab0, 0x9186de2cf4d4d434, 0x00000000000001cd
        .quad   0x7d5a2f54c9daa628, 0x42936a46261bccdf, 0xba2aded43e301c82
        .quad   0xdeea10657692026d, 0x069a2e67cc33dcc4, 0x7be9613f4dc446ac
        .quad   0xd8310f6180d81a08, 0x91577da92fe67f1d, 0x0000000000000177
        .quad   0xa11e3b589388466f, 0x9dcf478972ae219d, 0xa2eb3e26595f3e69
        .quad   0x79d0ae1221078c6b, 0xff72f7cc70b4c543, 0xb07ffa0a957bb295
        .quad   0x955c5bdf7cbc762d, 0x50a8f78bf1ff52f4, 0x00000000000001d2
        .quad   0xdf601f2dd81e98d0, 0x2e9b7f0f45f0c9bc, 0xc20cdb79c2bc557b
        .quad   0xc95a0765f25edfa9, 0x4df5993b2f027a45, 0x0928f4b3e0758744
        .quad   0x43b71a46ebecdd1d, 0x6fc0469118d38fdb, 0x0000000000000133
        .quad   0x3ee9853107e99771, 0xb309aa57496ad6e3, 0x80c4d5520951702b
        .quad   0xe9198b66822afc36, 0x87c324165bae3fcf, 0xa701109ff4b5d3ed
        .quad   0x817c6ca4f771256d, 0x80ecc924232c0151, 0x00000000000001bc
        .quad   0x12d394392680aa6a, 0x3b0b26ef5d4f96ed, 0x1590ae00d91e1ae1
        .quad   0xc873d7bf8de03f99, 0x1bc1852f5098a92a, 0x4c75b9657300d77a
        .quad   0x3e5bb0c82a043295, 0x36b27478fb2a79b5, 0x000000000000011b
        .quad   0xf50c211b54cf835a, 0x595a6fef0eb7e596, 0x6416ac98f380698c
        .quad   0x6ee2bd59cd004fec, 0x0df0ff7efb2457dc, 0x3ce0c930ca89215a
        .quad   0x87f85bc52f1a6025, 0x3600c0baa6753d36, 0x00000000000000a6
        .quad   0xb871a6a11c9f78dd, 0xcdd8b111ca2bd342, 0x0a0a24eed48dd59f
        .quad   0xad6a9c034553d048, 0x2c09d3ec76081373, 0xd96261d2f808098d
        .quad   0xaa2836130f6c8782, 0x79b96730dc19c7eb, 0x0000000000000015
        .quad   0xc4860bc2599a042c, 0xd309cd21a1acc305, 0xe67c423a52836ac7
        .quad   0xf83239bb3645c0af, 0xe5c36425103d16b1, 0x73dda116b90b7563
        .quad   0xfb7d852c42ed0d1e, 0x4cdc4c492f6edef4, 0x0000000000000176
        .quad   0x7938e8f79ddb03f0, 0x47e9947a6a1422e7, 0x451d29106b5c1bdd
        .quad   0x5d072e3a262351c8, 0x40728abd312b4b1c, 0x1f2220fe1ced593f
        .quad   0x84b28a4d49ab2f2b, 0x6389f37459bd645e, 0x0000000000000167
        .quad   0x3a7b305e8dfd68da, 0x456e3b18b8d126a0, 0xc897406a9619d659
        .quad   0x501083dceef60367, 0xfb8440a8f30aa672, 0xc1c1a1efdd6db2e0
        .quad   0x55fc5eeaa2a11ecd, 0x71f03762648f22ff, 0x00000000000001c8
        .quad   0x607244bc94d8ccc4, 0xd9df5305864a8da4, 0x721f1d27e70605e2
        .quad   0x5663baab9f72019a, 0x4355d971e366eb59, 0x25bcc4bb51144a1e
        .quad   0x84cb873e80dd4dd5, 0xf37a0233e35af777, 0x0000000000000017
        .quad   0x098b7dfe6b6f7b63, 0x5fec39e217059411, 0xaf933ed0a2bc77fb
        .quad   0xbb9fb1b653b8c7cb, 0xa2ef31c8b354eaf2, 0x09c29b1962a5898d
        .quad   0xdec4912ef115f183, 0x220d38ddfb45693d, 0x0000000000000079
        .quad   0x13643fed8576647f, 0xbd9ffee8b1015271, 0xb1156ce3e474efca
        .quad   0x0a2977987647f40b, 0x38f8df6874050944, 0x0117982abcbf21b3
        .quad   0xcebecaee98b17a94, 0x30f218fb231b75da, 0x0000000000000139
        .quad   0x87e35df4287aaa66, 0xb7a8f8677ff129fa, 0x3735f3144e9a6db1
        .quad   0xd9d26130b90b21ec, 0xa472ec5dc5a1fce2, 0x43e6da22563d52d2
        .quad   0x96c4ab065d32a1e1, 0xbd5a3452bd4e1b40, 0x0000000000000018
        .quad   0xa828ed943faba965, 0xbb41d23b65810ac1, 0xfcde544e24af16c2
        .quad   0xdcace1f88b362dce, 0xcad77a514e8ea739, 0xc5111c3b3ed45b33
        .quad   0x98e49f72c76c20ac, 0x4163665c55d9c02d, 0x0000000000000081
        .quad   0x5fce64ea961abdc6, 0xdfc4a20191dc0be0, 0xd94c7e40d6286e2d
        .quad   0x231bd71b4ce96eae, 0x9ececc700d624afa, 0xd908a612563c57d5
        .quad   0x1223a69de0e31faa, 0x629aa2bab97db6fb, 0x0000000000000018
        .quad   0xa1074c8d76e284f3, 0xc124a98af906d823, 0xe961177aa5150c61
        .quad   0xd4e4e4cfe6204ad3, 0xfa536cbf2f24d6f4, 0x79a829348e3d6a6b
        .quad   0x55788f323b5563ea, 0x5e62dd41a82de009, 0x000000000000015c
        .quad   0xf47e326280caac5b, 0xec19e37d1dac771d, 0xd124afa6478f865b
        .quad   0x534ca3b7022a72bb, 0x08251653dc1870a7, 0xda3af5b497d94482
        .quad   0x0966c6aa70c283bc, 0xb8b4ea47f6e10408, 0x00000000000000fc
        .quad   0x265c9b59397a437a, 0x2d82cadffc9ad7dd, 0xe3ff3f2e724db0ee
        .quad   0xd84f5f1e969f7cd2, 0x771172ec146345c9, 0x7e599aba75aba675
        .quad   0x742627ccb70c96cb, 0x8082928808b12d07, 0x0000000000000135
        .quad   0x19dd875753a709b8, 0xcb6f2d087e082c76, 0x2bd85961f90ba517
        .quad   0xd30d70a20b6bb789, 0xb365846b89c50380, 0x7237a9d1fafbb710
        .quad   0x99e5a9cf7cf1b09f, 0x580643dc557634e9, 0x0000000000000009
        .quad   0x33e3f4a64ccbc8ed, 0x88798033c99c78f2, 0x255529196883e218
        .quad   0xbdc79662c5955a6a, 0x2a103d52af094969, 0xb5f94e2738954db9
        .quad   0x46dadb0219517339, 0x4756d5d8a4517340, 0x00000000000000db
        .quad   0xae3232068a6550a9, 0x68f159d8c4054214, 0xdad884460934886f
        .quad   0x73f8e975d005b7da, 0x0be83c4344ec7a06, 0xdb6a085e0ec95392
        .quad   0x535c4d347a16e586, 0xdd8a2fe5d00b543a, 0x0000000000000007
        .quad   0x6634cf831e0fb095, 0x0e30638f6a459344, 0x72c2e16f4db4627d
        .quad   0x8863bbaa6cb0bdd0, 0x0450a572f0908745, 0x8feffc47576c8369
        .quad   0x1a64cf5ba891dfdd, 0xae1fdb278d0d00fb, 0x00000000000000f4
        .quad   0xc99d88f24c0fe85f, 0x4b91dd0441df2fa9, 0xaaf0c8fb990eb183
        .quad   0xda47abd39fa850d2, 0xb9c97fd8be86bdb6, 0xe084359a83e6ab2d
        .quad   0x54b58ed58292a6a7, 0xf87e37e8f8f63dc3, 0x000000000000019b
        .quad   0x0cbb74e8bc071f48, 0x1c59bd5a4ac4db8f, 0x0415c79d4af8e59a
        .quad   0x6676d2403518a3f1, 0x4d3f6cf178dbd1f5, 0x7b0000bedd838b30
        .quad   0xba83e506dfaefd30, 0x866f8987c25268ad, 0x0000000000000091
        .quad   0x51687c234642d9c5, 0x28ebfe0a7f52361d, 0xcb98e401f8004d64
        .quad   0xdca6f032e0ba4a1f, 0x6986bd8963f5330b, 0xc5857569a6ac5c52
        .quad   0x715cafcbbd6268a6, 0xbb039262fe27b800, 0x000000000000012c
        .quad   0xd61461f9970c5725, 0xf1c23cfdad9de3ea, 0x4e72a75761bf897c
        .quad   0x4b2651b0de4f5815, 0x2799669320e878e7, 0x3748e02197a01aa0
        .quad   0xf555b21d07c373f0, 0x3650a26f24d49e5e, 0x00000000000000d0
        .quad   0x0a1d1d34b002ee88, 0x04d715f5ee2ad5d1, 0xedea7c8aafd82989
        .quad   0x496a9a1cedd231ab, 0x362d45137b741498, 0x529fb5402b3c1d8a
        .quad   0x91c1a8fe3de82b8d, 0xba857db7525f2507, 0x0000000000000145
        .quad   0x4b2b8efe4bfedf95, 0x6a8f3a65a6f69a42, 0x28aae2c6fd0c1665
        .quad   0x97ecccb9f6fc683f, 0x95cde7af081050f9, 0xacfc67fa73b25c0a
        .quad   0x6dd2602c43e4d929, 0x75e6eb9bc61bc271, 0x000000000000003a
        .quad   0x60647a4d00f0c06a, 0x86841bbf7148b3e1, 0x64f1aa347098cfe3
        .quad   0xa39385313e469fcb, 0xdabbdb246f0577df, 0x8f1f4bf12a7d9fe9
        .quad   0x899acc8599f89f9f, 0x80ad68a6247b993b, 0x00000000000000a1
        .quad   0x88a4d4f2167d5c5f, 0xa959808ac38931cd, 0x0ef68b1691a92b11
        .quad   0xb36ce501ca3f4a3e, 0xbc8d6382665c80c4, 0x9c3e57afbbef9024
        .quad   0x08ef7d5487abb48e, 0x882ce30604c92b1f, 0x00000000000000d2
        .quad   0xef23ff7325f9e495, 0x268bf778d53da13b, 0x01702d85283e78eb
        .quad   0x5dc0fbb4dba219e5, 0xdc8329299001f814, 0xc7bf9aec0c623a6b
        .quad   0x9a2e2dfcdc0315f3, 0xb0cdb15de097c15a, 0x0000000000000163
        .quad   0xf5a8fe12c67461be, 0x8f313e3019fddffa, 0x7c8e03b3bde5afa5
        .quad   0xab465d7ed423b26d, 0x4906ba1b8883bc3c, 0x1879581974ca0c9f
        .quad   0xbc418492cced2801, 0xe7229c03ad863054, 0x00000000000000bc
        .quad   0xe0c0392958f74f37, 0x90bc03e8b874c034, 0xb101443e74204e79
        .quad   0x3c6951a60be60d3a, 0x6235f60e31bd26c2, 0x10078bdc469252cf
        .quad   0xa8836cbd207b1908, 0x04bc5550a7af7339, 0x0000000000000198
        .quad   0x4c34c051255fd6a2, 0x43c3958a8d54d617, 0x0223645c72590190
        .quad   0x350375b4aeeaf762, 0xb0464003a380a33d, 0x999bd070be1a50d4
        .quad   0x62dabc826dea3a6d, 0x9b85b6c132407900, 0x000000000000011b
        .quad   0x495b1bc25f62f0ba, 0x45090ae8909fa4e1, 0x7dd0c8fd128cb491
        .quad   0x1da6815185484172, 0x109d5974d4e1b6c3, 0xcad52ae7e6b9f5d9
        .quad   0x971e11d626472cda, 0x576a240ef75d2877, 0x000000000000005a
        .quad   0xc943d7e971bc7226, 0x378f9839b6976814, 0xb1d0675f24e8b7fd
        .quad   0xe3552323f800315c, 0xced36d8f766ed4c7, 0x242f728417125e17
        .quad   0xa5f8dead7f7d93dd, 0x4fd73dd3b27f52c7, 0x00000000000001e0
        .quad   0x74392ed853edeef6, 0x351c784c73cc6ebb, 0x122d9b3eb713da68
        .quad   0xe83d4522c130cfb1, 0xc49b24642127ccdf, 0x6d7519fade7c6b02
        .quad   0xeafc48dfbfe04baa, 0x839f018799ba2348, 0x0000000000000065
        .quad   0x6079dedf55d62c3e, 0x91690c110dc4c631, 0x132ce1b8eba8cc69
        .quad   0x8e2480680c19ef4d, 0xd5f281072d044636, 0xb1a9f1ab782a020a
        .quad   0x7da91d8d5d16392e, 0xd935748ff06c881d, 0x00000000000001ea
        .quad   0xbb078f12dbff7786, 0x2d3da5dd73971279, 0xad3bcd238cabe0f9
        .quad   0x23c1e272787ebdee, 0x304c8430b4c94890, 0x12da53e8248c8e4c
        .quad   0x74b76b3d59ac9226, 0xbbbb57490ebc8a33, 0x000000000000005d
        .quad   0xa9e32f4b1c86fec9, 0xe928b12d748d2d5f, 0x5ee91496e4d10eb1
        .quad   0xbbfb3fe84190677f, 0xf9ec6288ec793b5a, 0x6fc1cb1e68e9a773
        .quad   0xc607b170c994ad68, 0x19c34c294b7cf1f7, 0x00000000000000d8
        .quad   0x2f373752ddeb8a6f, 0xce9f0c6e50cb46ad, 0xa8e7b3fc5e4922f2
        .quad   0xa1cd113f4ece7bea, 0xaecf27790084d738, 0xbc4d6fdc5a5003dc
        .quad   0xe3fe90e4aa704dac, 0xccd8ed31c667ff76, 0x000000000000006b
        .quad   0x1a78fd0266574f5e, 0xf8208b75d9760eff, 0xfe552d9df8752540
        .quad   0xb3863747480df58b, 0xdc3470f518683f0d, 0x2aa7e0cfd2261bbb
        .quad   0xfc7da7a3e7c7323f, 0xc20ecb314466fceb, 0x000000000000012f
        .quad   0x04ce7a1d334d3247, 0xeb7b558210c2da19, 0xb61ec12ac23110fb
        .quad   0x49279c0021f91fde, 0xf50b5e68677365f4, 0x9556848e149500be
        .quad   0xc8e64961d3f29f86, 0x45fd4eef7a9ff1cb, 0x0000000000000124
        .quad   0x7ae2073dcda1b408, 0x610682ea20897613, 0xeb9139c335785e76
        .quad   0x20b980aa94806e85, 0x2ea3ec7a147237a0, 0xe367df4b2de6e405
        .quad   0xa87c6bffee6bbc88, 0xc0af2af6c5d6c202, 0x00000000000000d0
        .quad   0xc30362940ea39919, 0x7f0206f298c54634, 0xe65370ed53d94e40
        .quad   0x18daef45c5531389, 0x86d40a8f17f67ecb, 0xdb55e88646cb0903
        .quad   0x377a9061b4adafd8, 0x9df05126b49c512a, 0x0000000000000143
        .quad   0x3b057eaba45d4deb, 0x0491adc2d9f70a6b, 0x801d191b84f4cad3
        .quad   0xfd01506d8ece6ecd, 0xd2020aae6c20d7c0, 0x92ef4e9002258813
        .quad   0x3f48020a46a7ee0e, 0x58c3829c2a908d0b, 0x000000000000013f
        .quad   0x1f97918bdcfd9686, 0x28d4f46f36386693, 0xce1a3d88594419f3
        .quad   0xb93810cf87ef8f42, 0x46c9116c9953daf7, 0x7be44c43b9edd152
        .quad   0x8c2741235f7e557c, 0x9af823ce2b2abefa, 0x00000000000001a2
        .quad   0xc4e5f7bfe1a6cddb, 0x60bb78024d36851c, 0x4d55f22095fd20c6
        .quad   0xe8a6b7bfba2124a1, 0x7971a256e96393a4, 0xec344f3ca5e69c90
        .quad   0xf050f8da5626ba98, 0x25a4a2e11c5bb586, 0x0000000000000052
        .quad   0xb3cee52371b6f975, 0x628ee80aff16d12e, 0x57d1db383822dca2
        .quad   0xf27488ce20b5b1a0, 0xbece3837d99ea16d, 0x35a079cbbca74bab
        .quad   0xed57eb987fbd2132, 0xe8c5536625aefaa4, 0x00000000000000f6
        .quad   0x7c5cfd0b3851c6f8, 0x3d36fab6dd24d083, 0x1eb5f33c9df28762
        .quad   0x067cdbba717108f8, 0x718f0900057b661e, 0x1c04ce9eb0405f2a
        .quad   0x4758ed23276edfd7, 0x38a8a4cc49ebffc6, 0x00000000000000b6
        .quad   0xf8f7fff5187e4e90, 0x52460591b3383c6b, 0x13b7569190a9e369
        .quad   0x3b9ceadc9ec35ece, 0xc5c079a862c964d9, 0xfec35631e77d146b
        .quad   0x6307f8ae81ab3016, 0x4141eb46798d7b03, 0x00000000000000e6
        .quad   0xdcc76d06449f194f, 0xa2016de87c475c0a, 0x029fe833c272d1fb
        .quad   0x25d55a345ed91d74, 0xca710228f61d08a6, 0x9c497040c1baac22
        .quad   0xef83eb8d2b784606, 0xae537d8481d9cf46, 0x00000000000000c9
        .quad   0x9b4dca5e11bd52cb, 0x2db76d1030f5b033, 0x659eefc1eddf52de
        .quad   0x42fdb23eb77a636b, 0xd71fb90ec6744760, 0x1d06210de18bab8e
        .quad   0x0d2d38459e1a072b, 0x3cc70209b2fe0987, 0x000000000000014c
        .quad   0xdd83c749cfb4649b, 0x1ff84fb037adf382, 0x09b974c556418df5
        .quad   0x266f8344ea262a41, 0xdb17fe6396717d50, 0x4346315ad4882856
        .quad   0x338958bc1d9d8dd4, 0x9221dcc364b1305f, 0x000000000000003d
        .quad   0x1d04b67a06a9dab7, 0xe1b1445f016bb902, 0x923244edfe3437c2
        .quad   0x51e2bcb1d759a650, 0x4c810d1ade5d2c5a, 0xef6a4771e6e378d0
        .quad   0x22a941a488533d56, 0xa9c6dcfe04fff980, 0x0000000000000127
        .quad   0xaa0d2e45827c66e2, 0x952a586a66e56733, 0xf45ddcb7e49970ca
        .quad   0x56aab29fe5e06c6b, 0x601062252321d30c, 0xfdc53ef5c2b33fef
        .quad   0x41a5287b1a519c30, 0xf9fbf38e4f5a018b, 0x000000000000004e
        .quad   0xea93620b5b9fb398, 0x0bcf4f213a78ac9d, 0x6d0567e5a134c50e
        .quad   0x1268a9a601001e13, 0xecde8b5a7b234995, 0xfef57eaf98a9ccff
        .quad   0x4b41d149dc4c9287, 0xc91a50cdff569038, 0x00000000000000c3
        .quad   0x1e8257a052e1ef78, 0x8fdce42f00293b71, 0x4d16627677aced90
        .quad   0xb04067729fbe323c, 0xc56c693e19d72ee0, 0x02d9031d2d034bf6
        .quad   0x00ec7bb76c37c832, 0x11da8350a986b721, 0x0000000000000029
        .quad   0x016829f09db2b873, 0x54131eff94be0560, 0x97c5abaa47939a8a
        .quad   0x0f06a9363231e693, 0x7826bc72e134383b, 0x7192ab14bdefa378
        .quad   0xf24d4c874728e5d4, 0x0e200fc715b2e31a, 0x000000000000017b
        .quad   0x698bc3925423dd2c, 0xc2022e3fbe7c1a75, 0x7ee66e4f1ce00932
        .quad   0x0cfe8e968c4f35c0, 0xd50854c61207fda0, 0x5ea3d21328901320
        .quad   0x68fa888ef6d6db62, 0xde7b7a48352886ab, 0x00000000000000f3
        .quad   0xef565329b868b9e0, 0xa3198c5fa11f595f, 0x4aa164e1d40039a1
        .quad   0x423a8ac4f8fe6e64, 0x69b66fb5dd12f379, 0xe7c1d62fedc881eb
        .quad   0x7c09c8aa1babecd2, 0x58ab334c64bacf10, 0x00000000000001a8
        .quad   0xef2bb3b072237c1a, 0x22f36b0bb7cd3247, 0xc9a4ba3bae62873b
        .quad   0xbc71aabd5da2a5c8, 0x0097612ae11d8924, 0x95bbd41321f7d966
        .quad   0x50bdff236c922b9f, 0xc21e4435c415e826, 0x00000000000000ed
        .quad   0xc56a6558afd58b08, 0x72ece68587e15336, 0x471e928c65a3f55e
        .quad   0x64b1d470c91c78aa, 0xd9235e47421866a0, 0x2db17a06d299a43f
        .quad   0x269e95e293d38a07, 0x838fd61b95e2ee66, 0x00000000000000ee
        .quad   0x44d39e0fa4e7a368, 0xd344dc718d82f1cc, 0x41105ccb4f0e06ab
        .quad   0xebf7a0e571428592, 0xa5a52f7ab137d53d, 0x0ba927eaf806be3a
        .quad   0x4c3199e308c60966, 0xd99ab5ddd06019b1, 0x0000000000000164
        .quad   0x45b3155750dffea4, 0x6f7274f5c2baf868, 0xdd478e68811b5aad
        .quad   0x666f4d19bd0278b6, 0x2ac6dd8280a92afb, 0x1ff7a78c6f089189
        .quad   0x8e16ff7671b9010c, 0xff87dc8968eaec4e, 0x0000000000000183
        .quad   0xecd4c8fbc5f932bc, 0xb70a0828a33fa2d3, 0x2fcc8f8f6e2643df
        .quad   0xfee33dd5861eeded, 0xf5242fdbfb83e5a4, 0x67dbe1687526d677
        .quad   0xf0a2e49b52edf728, 0x7863a52aec4346b5, 0x0000000000000015
        .quad   0x0fe700d65aef58c1, 0xddbf09ce86d6fd2f, 0xbfe0fe94edc44056
        .quad   0x221df6a17d963d67, 0x585c501911f1a439, 0x79d29810fd580f76
        .quad   0xfc5bb86226b90c0d, 0x6935cc47d88251b1, 0x00000000000001cd
        .quad   0x3b1379922e2a5ebc, 0xe708c40b11632584, 0x2de71b33edf17666
        .quad   0xc12c9f932162e5e2, 0xe71231871d9d319c, 0x6b730ea2c810b7e5
        .quad   0x4e5526f5d6d92d74, 0xea2b2c8951c18818, 0x0000000000000055
        .quad   0x53e65e18f16af72c, 0x2083ff4fcc825df9, 0xefa9f2cfb2b9aa42
        .quad   0x866b8d5b3c43fe7a, 0x3522bc8ab099024e, 0x9ba6ecc0e375c00c
        .quad   0x74f1f031b27694fe, 0xe7359fc3e5243511, 0x00000000000001c8
        .quad   0xa9a35bb910962fff, 0xef8088305103b292, 0xc2cf84c07fa91030
        .quad   0xe8086e2fc9a73fb9, 0x79b93a6f63fd9f93, 0xcace6406483bfd27
        .quad   0x3b9472b7a40f010f, 0x330b8abfd2272561, 0x00000000000000e9
        .quad   0x1c2e54e559bfd4a6, 0x3205250b8e0b7d6c, 0x4592212d8c77e323
        .quad   0x53a5d6c95351684c, 0x0cb8a0e5e1527345, 0x6d1540bdc73047e9
        .quad   0x165e2c8fe731d7c5, 0x66deb1143ba32af6, 0x00000000000001c6
        .quad   0xbcbbfb2bfa999dcc, 0x767c9ea7a2970d68, 0xb603119ed84dd663
        .quad   0x8cb85c8e93ea5974, 0xf2582900724c4693, 0x5827ecb5cc40c60f
        .quad   0x5475cbeda90e641a, 0xb84f3d0d5f9456f8, 0x00000000000001fb
        .quad   0xdc3c9a9e4596e848, 0xbf083a2dd7421b77, 0x2bb2b465356bd662
        .quad   0xc4d18e8eb8f74880, 0x6e9db39b5ef9934a, 0x6c163e11fad5ebe2
        .quad   0x051e951c2824d5a5, 0x50fef1d67886b451, 0x00000000000000fe
        .quad   0x7f289d69fa51f75c, 0xe57ba125ff880d5f, 0x4c035c968d0b628f
        .quad   0x10b2f2f64d15b2db, 0x770dc7fca292fb6c, 0x8563806212f72538
        .quad   0x7ba4824128ccbb34, 0x9cf3cae8687db178, 0x000000000000013a
        .quad   0x575610dc114aa5d7, 0x6448e7dc0166a4ce, 0x37efe5592c5f6437
        .quad   0xf6a3888d29c091b7, 0x076fee75fb5c7ecc, 0xa7256b6227347a1f
        .quad   0xcdc38f8ee9d9e3d2, 0x1b6ebc5c5edae834, 0x0000000000000105
        .quad   0xc03d30902c74f32e, 0x893dd70802e67fd0, 0xda8f1621b8146e21
        .quad   0x4028f6c30ae7ee88, 0x9545e77200c2fb52, 0x066982b841c008b4
        .quad   0x4077cfea4db0eede, 0xf70c9bdfe871dd78, 0x00000000000000a4
        .quad   0x84459b8345f30329, 0x1bc7eb5d9f20cb32, 0xba7d90e1d9919dca
        .quad   0xd29e67bf547524cd, 0x166787a23201223c, 0x3013a7395d1fedcf
        .quad   0x12c3ce38d5aaeba6, 0xdab81b4c51fbf1ed, 0x00000000000000ea
        .quad   0x900ff0d51f6d8814, 0x476ba37210c8a417, 0x5f0ef315721a57df
        .quad   0xc57eaebaf1d2cb47, 0x665c60691ce80e89, 0x45aee6ddf01b57d9
        .quad   0x9eb1ed9cb48fcdf5, 0x15979a26c9b2c01a, 0x00000000000000ac
        .quad   0xb582ac5fecf5b14b, 0x209de04ae7c6f84d, 0x5916cba359353534
        .quad   0x169c64b1beea6746, 0xec8ab84e8e2838f7, 0xd3885568950e8695
        .quad   0x412b7262699263ec, 0xe7916703bf0f55b1, 0x000000000000015c
        .quad   0x68bfff1bc58d2b2d, 0xe5cae30982ce6818, 0x3971a34d8ad726e3
        .quad   0x5e3ccc7a7f92cec8, 0x0977e324b6ae6987, 0x129c2beb4e5abdca
        .quad   0x3ec5a08d6ff00224, 0x173cd2d08058da6d, 0x0000000000000186
        .quad   0xd74975c31e664771, 0x5a2c5049183c813d, 0x8de032da4f91b829
        .quad   0x70eecac3e3f7ba1f, 0x4f05f5ac5ae1247e, 0xc083023915ea2ee8
        .quad   0x951dc1cd5a690370, 0x55a7e748d221b636, 0x00000000000001d5
        .quad   0x6f78dcc54591b77d, 0x358691a9318eaf25, 0x52c843350cedb7b2
        .quad   0xeb7c3528e79a3da8, 0x2ba64add3642a6e6, 0x330be6b68afc44e7
        .quad   0x5fcf7030d3cc0117, 0x8caed44d4d79a330, 0x0000000000000068
        .quad   0x76296135bc59a2eb, 0x56f2c2fcb78ecc99, 0xd958282822a46702
        .quad   0x549554c995efe1b4, 0xd9f7e80caeada8f1, 0xa7dddb52c29ef203
        .quad   0xb3b38a9ab9130f1d, 0x8c9461f28eb5ff09, 0x0000000000000134
        .quad   0xdf673ca95dacb8c5, 0xc592a0d46f49cb68, 0xf2175d7171bcf70f
        .quad   0x3306aa844b049fc5, 0x07f13b3bfd478a2b, 0x81bb4cb87c9c3148
        .quad   0x56ec5a2a5b3a218f, 0xa044e4e4cabff00f, 0x00000000000000bc
        .quad   0x8b1a5fe32e87f2e2, 0x16104e31514aa49c, 0x8da530ae493914aa
        .quad   0x4fddc334ac69e96c, 0xbae262db14c344dd, 0xc3db5728bae3d682
        .quad   0x915f01365046935b, 0x1343efdaf62e2597, 0x0000000000000160
        .quad   0x5a8dd0ceb3c94394, 0x7450d8bdebf275e6, 0x4694e54bbc05f345
        .quad   0xf7f247da18517a92, 0x9110dfdd8a736fb2, 0x0443c62648650174
        .quad   0xb7b1c8ee5daded5a, 0xd005e83eb42582b5, 0x00000000000000c5
        .quad   0x90170042afb91319, 0x110ea714c768bad1, 0xd473f796bf43a807
        .quad   0xa900584d655a9f2c, 0x17ff230a7319a3a5, 0xa05f86c4d9b49ade
        .quad   0xc6afcb446b52a8dc, 0x7d88ebb563af6e9c, 0x000000000000003d
        .quad   0x353d023c6029c2f9, 0x6e1005a8466722fe, 0x5608795f2495851c
        .quad   0x5201ddb86a4af6d3, 0xfa8cb33eb299c060, 0xf1cc4009352fd482
        .quad   0xa911e885b30b87a9, 0x37d019863eaddd0e, 0x00000000000000b2
        .quad   0xe938c8ca1a29f04e, 0x4575ea0683dc416e, 0xe4d235f28030fbfb
        .quad   0x0d6fde2e3b6db12c, 0x3c5f56e5e9fcdec8, 0x516069a8bfd2fb5d
        .quad   0x17bb929b9636620b, 0xe2a6a6d70c0ee802, 0x000000000000001b
        .quad   0x84bd20bf09578cb5, 0x46d6e4019e9bd9c9, 0x4548504d96bb7786
        .quad   0x473c3275b97ab14a, 0x3a83098453401b8c, 0xd71a9d422f1cfca7
        .quad   0x5e53219ed3d8d8aa, 0x8e944fce7201ab3c, 0x0000000000000137
        .quad   0x1261be7d5676b23a, 0x40c52afd0653a4d5, 0x34351a1e4e7feed3
        .quad   0xd966e417c1c201c4, 0xc5acdb2e4966997c, 0x0739b80643518192
        .quad   0xf4f3145e6fa10bd2, 0x8b8c5f141105ef07, 0x00000000000000a7
        .quad   0x747e63f41d8d47d4, 0xcc03a26b50a0622e, 0x187a2774b652e59d
        .quad   0xb92e3d913b539d3c, 0x7657d3d1f0652de0, 0x56b3556305280f0d
        .quad   0xc79318394f168458, 0x2355c760ff55f79b, 0x00000000000001db
        .quad   0x822cdef6f7383982, 0xee6fe512892a1313, 0x750a796b70b8e98c
        .quad   0x3c99a90374de58bd, 0xdcdf73d23582d4a6, 0x106c5e8e277b140a
        .quad   0x4a8973da49b6309f, 0xb450e26f2f34c4ea, 0x000000000000011f
        .quad   0x8367e56e6e240e4c, 0xcdd4598bddee41d2, 0x0aac334d74e9d7d2
        .quad   0xe6c00ce724a1d793, 0xe136d631c0114e10, 0xde4f9dbe1fabc939
        .quad   0x059d0513ad8ad3ae, 0xbdc89845f6363472, 0x0000000000000026
        .quad   0x441586f0404ad465, 0x5a042c04068a9fc0, 0x17fd0a84cf4b1dad
        .quad   0x8e189e2299f1d308, 0xc1e38eaa9cffff28, 0x9a09948f062eabcb
        .quad   0x10d7c137aee10749, 0xc5dd56021303c5b2, 0x000000000000001d
        .quad   0x61406bb22e5a05d0, 0xf13e6ee332c97dd2, 0x7e06e8c651b2b3cb
        .quad   0x98d88e190a645ff5, 0x0b9763dfdde67e6f, 0x3e1f45114839041f
        .quad   0x390c8dac3c5db3a6, 0x8f2c64b17dda9069, 0x00000000000000ab
        .quad   0x7caf66e091669b96, 0x3836e55877adc1e5, 0x7e120be6beddec3a
        .quad   0x500df76303183988, 0xe516a6880b89a473, 0x5cf1df11c35b5523
        .quad   0x2ad03ea42bff968b, 0xe2d55bf5f86c8d0c, 0x00000000000001d1
        .quad   0xba09564d8a24a834, 0x92c816f859507bd0, 0xd4a1f1b8f3e9eb4e
        .quad   0x009d1930c2a0dbbd, 0x4079c96169580bef, 0x9cebd8efdbfc1c95
        .quad   0x1ce1362ad0c285cc, 0xa33e433a05b5cad9, 0x00000000000000d9
        .quad   0x4e6016bf9a098098, 0x4f1be4e33c1326d6, 0x8d600886f3932a20
        .quad   0x8762870eb9465c19, 0xab0136b14f06e555, 0xdb353cd2d6301965
        .quad   0x6cfec4827bf32a71, 0xe32073d1110ee968, 0x00000000000001a3
        .quad   0x738a8493175f40d3, 0xe4bb90bbda63dbe8, 0x85550af184d70afc
        .quad   0x54c4ae22a4b48d7d, 0x63566d77979bdd9a, 0x551efe984c5482f9
        .quad   0xff7f0f66f3568fe5, 0xb11d9e101b91cf38, 0x0000000000000170
        .quad   0xb8c9db64a3642b1b, 0x9543c5671e669d83, 0xe835a5aa9519637b
        .quad   0x12eafa32c20a29f8, 0xe3d7968ffc6017ab, 0x94bdeacad436d839
        .quad   0x534b64604b900fae, 0x1a8413683c0e82db, 0x0000000000000131
        .quad   0x1ebbede3baeebbe7, 0xbeed5932b61abd55, 0x1d1e319c12932089
        .quad   0x81a671f0c3b61b2f, 0x5c21e48660c27330, 0x52ff086ac103fc44
        .quad   0x0556c5910335fd88, 0x520a09cee943acdb, 0x0000000000000010
        .quad   0xdba3b7ead7a6cdb0, 0x9dab49e5384d2ea8, 0x1098d4c3093c6d51
        .quad   0x840acf24359248b5, 0xb6ee64c0317e9fa6, 0x32a2b7294a7143ee
        .quad   0x85aa4d918e6fa9e1, 0x562ff6c78950e354, 0x0000000000000043
        .quad   0xa2cdd3f4c01638e4, 0x42049b50dd2f82e7, 0xe31b8236701f1bc1
        .quad   0x749872b74818e8d0, 0x308f48497680dee6, 0x7d4ffbaafb669ab0
        .quad   0xd88121803f02dfe7, 0xa82d1f4e23b41a94, 0x00000000000000da
        .quad   0xd6c38228e5ecb96c, 0x2604e2f4e2a868b9, 0xfebd0e8a47b279d2
        .quad   0x6b10ad80ba50edd6, 0xe2ad2eebaa018a11, 0x298e5970b72a6e4f
        .quad   0xe8038c1380b97d20, 0x6b0cb6dfa61c7c9f, 0x00000000000000d2
        .quad   0x6d302e452f43b391, 0xc2e7cc337472589f, 0x75911dfeac880dc4
        .quad   0xaf5f041757318a9a, 0xe579cb2e0abe8868, 0xcfc5e8f17dd24553
        .quad   0xc79850132f5ef197, 0x8142f20470f46e6c, 0x00000000000001cc

// Block 3: 64 entries
        .quad   0x14e8ec123a8467d2, 0xc545b99e942424e7, 0xe4f7c0c8560a27e5
        .quad   0xe37d560ba3c3adea, 0xeec8333c53d802aa, 0x16af80f9d79313af
        .quad   0xa7e5dfbe78cd8824, 0x1dbe4440f548532c, 0x0000000000000156
        .quad   0x4b7b693983e89fcb, 0xe36cebdd6e8efe14, 0x1f9bdcebdeffd0a9
        .quad   0xa9cd904ae6e83f85, 0x5c26813bd1a66c9c, 0xf4749a6a294a2861
        .quad   0x93a43290aa042044, 0x0627004e63633f87, 0x00000000000000f1
        .quad   0x1c1390426b59782f, 0x958b91092d3d7cb8, 0x845aa6b10c76757f
        .quad   0xb4edede7dab93a1f, 0x8f1af238e0dc7da2, 0x030cf407dbdb64c4
        .quad   0x0929f0bf489a7868, 0x68f2046cede003dc, 0x0000000000000014
        .quad   0x39dab36934d498fc, 0x3642afe12f5352d7, 0x039bccb11a4352e9
        .quad   0x53521f72c58735e2, 0x9cdfb7399490cf36, 0x676799ced3cc0f11
        .quad   0x1fa5d3ce4589f5da, 0x3120cf2e3919f82e, 0x00000000000001ac
        .quad   0x71e35d17bb2dc694, 0xa5469b311007f082, 0xdf291b17ac274be5
        .quad   0x900e7744af0a4b30, 0x29088ba2b033629e, 0x801387e891e12200
        .quad   0xada28ce12a236326, 0xe240755192a644cf, 0x0000000000000049
        .quad   0x428cf97cabfd259e, 0xbcdb8d1962b24c39, 0xb4a543bb6219ced6
        .quad   0x769792044b54991c, 0xdda365e2f371779f, 0xfaebb7787279abd6
        .quad   0x46efa38c2974972a, 0x77b6960c39fd8362, 0x00000000000000fe
        .quad   0x0044e8e457aa8c5f, 0xd01127fb75dff3e4, 0x9696650d2bebf81b
        .quad   0xa40dc5a9302ebc8d, 0xebe8ceeb75b875f4, 0x74217346e7492a67
        .quad   0x4e29f4ec1bd918c1, 0x314166321ae6404a, 0x0000000000000183
        .quad   0x2e81b6c3de1d951f, 0x10efb155cdcf4e37, 0x53f9aacdff2265ab
        .quad   0xd8d47d1ad17212cf, 0x420bfffed31dbda6, 0x0acbeee5d871c77e
        .quad   0xbc361e6a20ea7ea8, 0x3dbb4221ec46beef, 0x0000000000000187
        .quad   0x4b031a622813e7ce, 0x021c7d942abba675, 0x5aa3fc161dc4df0b
        .quad   0x53b1c31689e20c17, 0x4a61ab1c497060d0, 0x19ec2f0dba0b6b12
        .quad   0x63cd3a3269ffa475, 0x76bfbcec7c6bf751, 0x0000000000000010
        .quad   0xb1082ea371214d98, 0x7ea75dc6fc927dec, 0xd449715e83b12396
        .quad   0x7eb1a4c32d689a26, 0x80f09bfd2d245126, 0x8d76b8a1dac99fb0
        .quad   0xf817b94cfc55b94b, 0x9a2ac42529ce5a2e, 0x00000000000000a6
        .quad   0xca19b777467b2824, 0x4d2e13e41554fce6, 0x2ea3a9c7f91ad466
        .quad   0xc552357d29a0bd6e, 0x6ffd519fa4b0fbe9, 0xc170cf7036a87f53
        .quad   0xa6475a3facbf6183, 0x3ae9cac799d804dd, 0x0000000000000084
        .quad   0x2b65d7a0dc0d2243, 0x4e66d8a0ffa5ff9c, 0x7f1c3c863523c995
        .quad   0xcf8df782dcc27aa8, 0xeb004b6d41bfc1fd, 0xeec09d6cee34a216
        .quad   0xc01d344c4b535214, 0xb31d4b38f4797c06, 0x00000000000000d7
        .quad   0x875a3d30dae2a639, 0xce880e92f7cb2ed9, 0x0ee00e10424010a8
        .quad   0xbaef65a9eb1eda40, 0x13a1cda343227cb6, 0x4d5b05b89f6a5a98
        .quad   0xd3e53020ee02f3c2, 0xeb31e5cda158ab0f, 0x000000000000013e
        .quad   0x371e434c314c6c95, 0x009a5034878a915f, 0x2844cdf30996f69d
        .quad   0x259a1690019d0439, 0x57f60886d4813653, 0x9e170fb241508873
        .quad   0x00a37ea895ce7d73, 0xa0f7b7791cac8355, 0x0000000000000011
        .quad   0xe2c4ea7f7566e951, 0x8d42da59f9a81d67, 0x9fa6757c06e64b10
        .quad   0x040ca9a660f16991, 0xea635ce93a720c5b, 0xf0a9e9c4a3c3a824
        .quad   0x57b5e5fe80408181, 0x6e91913e9e68c514, 0x00000000000001c9
        .quad   0x7832de94352800f5, 0x9c4458a1e8329ebb, 0x803a29570de689b6
        .quad   0x23c87750dd91e0b7, 0x0e6c0b1b54ce3b7b, 0x7e07d4fd03ecb2e9
        .quad   0xba330fb83717ea3b, 0xcb3d7402646cb082, 0x0000000000000198
        .quad   0xd54b2ba78cdf9323, 0xd53d2ef9b3cf6217, 0xaaec9097230944d8
        .quad   0x41b2e441a2648ba3, 0xe010d582276682ad, 0x951b341c3e338975
        .quad   0xedd9bfe58ed58ad9, 0x640da42152b74a6d, 0x00000000000000c9
        .quad   0xe1a88a806aa6108e, 0xe230caa42003fafc, 0x024d60a73a5050ec
        .quad   0x4d2024256a79d15d, 0xe86415825b84d9aa, 0xd1e68601ad883396
        .quad   0x0ea848a362265055, 0x7175778a4bec976b, 0x00000000000001fa
        .quad   0x8a333c2a7a51a81a, 0x89806c50ad45ec9d, 0xd60f63ce7a98bae7
        .quad   0x431ed197fa11bef6, 0xfca26ed7bb8ea12f, 0x3a8614ce345ad777
        .quad   0x7e6ce894ac92b3ba, 0x3303cc3e4ca888f6, 0x0000000000000092
        .quad   0x7e1cbffa1e90a591, 0x01ea7ab5f8cac091, 0xc2de04af2eb575c8
        .quad   0xbc16685ad8aeb400, 0xb007774ca721bc09, 0x3958b0155e02466f
        .quad   0xe5f5c47e0fab63cd, 0xed21e8e077a5de9e, 0x0000000000000035
        .quad   0x1fb999527aa044d1, 0xd5dc13d2d3267dfa, 0xa6becacdd37a4cdf
        .quad   0x474a96185a885363, 0x5e4ebf277f4d6b6d, 0xe872c53992e5fe00
        .quad   0x1e9f69e4d5987eed, 0xcf70bd7a6ad40a9d, 0x00000000000000b1
        .quad   0x5148b6ff06d593e1, 0x5168d31aac0d3d56, 0x37928b011187c120
        .quad   0xe72b5d285ea49538, 0x36a4766c06babfa3, 0x4f9fbfe006bba97a
        .quad   0x0c99f4394cac12ce, 0x701163ec3765a7d5, 0x000000000000018b
        .quad   0xb9e43b8e3975f516, 0x6d1b2e64733a1d13, 0x7b6556b2ebeb9dcb
        .quad   0x10ccb55a4bcaee64, 0xdb66c166ebef848d, 0x63cd6dfce8dc1ef9
        .quad   0x37522ec6ef42613e, 0xe35affaa737f0a29, 0x0000000000000066
        .quad   0x59197bfe17052b40, 0x463e2dcb0e9c06e6, 0xb92b4e2e8a4a00b0
        .quad   0x47c74460509feafe, 0x90af10ed1f38b532, 0xca497c3d7e60a761
        .quad   0x4793a5e9323a9852, 0x70b0097de6e700cd, 0x000000000000002e
        .quad   0x25472742fe9c5d07, 0x650a3293803f8922, 0xfbb2e1fa4997998a
        .quad   0x0cf711ef2f6f3245, 0x3ca635382f88e119, 0xd7de7a65482f9877
        .quad   0x615da4cfe4a23c1b, 0x10f1bb447d7811cf, 0x0000000000000013
        .quad   0x1539c6996daf4fc4, 0x7db224f6578c1637, 0xf2608ae43666b780
        .quad   0x4378b25b2d5ec84a, 0x63a9607a54fa0060, 0x6df05094d586a78a
        .quad   0x3ce56ac5ae94202f, 0x2f40cf6c40aad978, 0x00000000000000d1
        .quad   0xe4bb18890ae18a87, 0xcbcb7ba0dfd01f97, 0x4d4b79f669e7f61a
        .quad   0x4f0744e58c0bf98f, 0xd1fec39d37dcdfbb, 0x279d4d0ab994f1ce
        .quad   0x6723997687e69e3e, 0x183e84280981e8da, 0x0000000000000007
        .quad   0x73d44807d7c6e25b, 0xa816ba61b2e04adb, 0xc90f64a1a4109a41
        .quad   0xc76c13d9aee4b088, 0x7e94b34cfbb82dc7, 0x62ff3c4e3f8efb6c
        .quad   0xfb589ee931cd0b0e, 0xc6e835168bf7e292, 0x00000000000001a3
        .quad   0x0b93f83c8c48a650, 0x801b0d478af6b12f, 0x619f14c16d3c4b38
        .quad   0x41f298f790de8770, 0x25524ad4c15bd076, 0x1dfebe746993bf05
        .quad   0x6287b8e46df4032f, 0xb7cee8d4c4dc8fb4, 0x0000000000000054
        .quad   0x1263e3f31758fe85, 0x52af75d192bc74c4, 0xe2da4b52a8cbfc37
        .quad   0xe7dfd0ae60c03d33, 0x4c7e50a15d754a96, 0x9933d3c3b3ce1e38
        .quad   0x36a8732b2f357b65, 0xc63ecf2528e48cda, 0x00000000000001d7
        .quad   0xf04380b2be267709, 0x91ca826e1beb233f, 0x5518258cf38914d4
        .quad   0x18de03353efe1f77, 0x1c9b65e32d273a53, 0xf3381704390cde39
        .quad   0xd816b191b57b10f7, 0xede21fa81b04b749, 0x0000000000000191
        .quad   0x111f75b3ee2851c4, 0x2179ea156ae78e5f, 0x6335c5f4178c7375
        .quad   0x754990a7696de1d1, 0x18d44ef6802724be, 0xc15e5a957faeeee2
        .quad   0x6a19684073509859, 0x876ec224c0fb8d08, 0x00000000000000ea
        .quad   0x87abf60e57e2892c, 0xf2294769990d6717, 0x2aee638d515bd97e
        .quad   0x2cce6d53aeba6161, 0xea679daf6e9de33b, 0x5f3369c628fbbc6d
        .quad   0x888211b5e7eb1c36, 0xff0216a17419ca6e, 0x000000000000013a
        .quad   0xf7b8dccd960559bb, 0x83f34df338ce1d9c, 0xfab8ac3ccb97ed95
        .quad   0x8db1f4188ad82370, 0xe710c2a8f9c327fe, 0x2e1d231c58209f75
        .quad   0x9e1379ff309115f1, 0x7657643f51bd7911, 0x000000000000003f
        .quad   0x7dd777ed7445af8a, 0x79ec110fd5513b2f, 0xc7e093df1fddef71
        .quad   0x213e80ef58a835f0, 0xf9dd2310574a8004, 0x25cfd43ed2fc2fc7
        .quad   0xcf5247a96067b88f, 0xdce4b08cc16c67c4, 0x000000000000007c
        .quad   0x224dc5ef50021482, 0x8c48fae1f6e693f9, 0x112cf740512e492e
        .quad   0xd3ad32407a918e97, 0x70438cb7edc8dce4, 0x0529acfccf1b9a60
        .quad   0x339b7945e437dcf9, 0x4664a4ff1dc1c6e8, 0x0000000000000004
        .quad   0x85e46bf7afacc7df, 0xd4abdd3f9eb607d5, 0xe7d000cd51a306eb
        .quad   0x8dd50ad39b1b7b3a, 0x1af90015a72d1d60, 0x3fff67f04171dfd6
        .quad   0x6e4328a15ef2d4ce, 0x5fe2e3d906d61176, 0x000000000000004a
        .quad   0x80d4dc58d1255b19, 0xbdad45bb6df6c6e7, 0x1f640e757ef50175
        .quad   0x41b6b66486ab7759, 0x8bc5bb554ac71e62, 0xbfaef0b2eba2d665
        .quad   0xac06182c83b1540d, 0x440c82dd410f9890, 0x00000000000001ed
        .quad   0xc670aa8d9d482c4a, 0x42d6b0c8c3b36592, 0xe39510e5d31b7135
        .quad   0x2855b6217034dd3b, 0x1919e0a17b22b395, 0xe2666935ccab3b6e
        .quad   0x382c5a37bc94f885, 0x2bf4ed2794c6d89a, 0x00000000000000ce
        .quad   0xf2cb12c8d02242f0, 0xc467c99da94c4f13, 0x98e33a4f9625dea0
        .quad   0x562a1d477e18319c, 0xbb183f8d736e8482, 0xf528777c24be037f
        .quad   0xc511d65d914be795, 0x29bf45075903d05e, 0x0000000000000150
        .quad   0xce7a847a901695d3, 0x16a79cb92acfd445, 0xdf9b6f2714746866
        .quad   0x2daff4f51571111b, 0x889ad1e6f8f3c8d4, 0x45a544d52a8d9800
        .quad   0x2832ab77228e9ea7, 0x7f8cdec466c3badf, 0x00000000000000d2
        .quad   0xdb3d39fb3c24dc9e, 0xcc080cc1ab1a44e5, 0x98c3fa740be0021c
        .quad   0xec7d107fdf08db4d, 0x717fc5948a7e0a58, 0x82603e2b1cf89e4d
        .quad   0xb92186be87b437f6, 0x6494b11ef9860108, 0x0000000000000121
        .quad   0x7b0a630408a5cee2, 0x6d587926dd9a552e, 0x94832e89caac4343
        .quad   0x458729dc7b9a887a, 0x0f49a88625050872, 0x9b58c407f7193237
        .quad   0x6983fa9ddba70a9c, 0xe05e66e5d056b8a9, 0x0000000000000088
        .quad   0x090ea3f56248895a, 0x7b37a8c440f97747, 0x5215bae0259f889a
        .quad   0x18d9b4d70567cc7e, 0x2e201c2053e426f8, 0xf51e41e0eac24d89
        .quad   0x8ef745ef2068bcb0, 0xd5305f797a31f7be, 0x000000000000008c
        .quad   0x1d20c596b126475c, 0xa79b49f3d870a5e1, 0x9caee4f652adbc08
        .quad   0x517d6cfa7b205962, 0x4bed35a80ad02533, 0x323847c6a32b2979
        .quad   0x9abe955c084d3f57, 0xbdaf8ad44d59f66a, 0x00000000000001b2
        .quad   0x0ce4db192f443eaf, 0xc2cf463c989f9860, 0xc2a81f87d6fb2d79
        .quad   0x128e37ea65bc652a, 0xc99808673124cfc3, 0xba5f20809d51e368
        .quad   0x866d3a9eedfd89de, 0xb88acf1d23e41d6f, 0x0000000000000053
        .quad   0x29368952889d7221, 0x5cb0e43cdfaa1d67, 0xa5ce9c43fa30a419
        .quad   0xdf554d1f860a52f6, 0x0b546de0500a7bfd, 0x39f1bb40b612204d
        .quad   0x324020f723b95ffe, 0x01e428e6d0bd8066, 0x00000000000000d1
        .quad   0x00bb2d2790d7f28b, 0x706f055ef946b309, 0x8e2d9bba8281137c
        .quad   0x0b817fa1a3ff7a78, 0x135a99fe27a25f9d, 0x86de535df2d4174e
        .quad   0xf2c20d56e2b5520b, 0x0b9923553ccd4747, 0x0000000000000136
        .quad   0x344d328ef451d048, 0xc727790bc33bc3a8, 0x22beaebe9c865bf9
        .quad   0xe8b2f62d80d5f60b, 0x8a9c5d96a402f379, 0xab2efaa22f004fc0
        .quad   0xa22f3e3e4ff24f8a, 0xc4b26b3e17ede3db, 0x000000000000011b
        .quad   0xb7897c384a24567b, 0xda79de57eb1147f4, 0x2d5f0c6b0860eb4a
        .quad   0x4c78c140ed67ff92, 0x438e1d50c1c1b84e, 0x74167e2142a147f1
        .quad   0xf25d362f75dc5dcf, 0x91ce62d56b024631, 0x00000000000000c8
        .quad   0x4999fd1c2a0b7df1, 0xa3ac3e49cf633bd9, 0x098b53f79bee979b
        .quad   0x604d960db598f616, 0x212cf3376134f699, 0x19727a71262fd886
        .quad   0xa17dd440777c70d4, 0x2a6bc31bdad96f93, 0x00000000000000f5
        .quad   0x89a98d065e4c326a, 0xc08544f0907f2300, 0x5e44c3c260de09a5
        .quad   0x1fec63b813332c67, 0xf83f296ac2fb2df2, 0xec6db88d1ee64bfb
        .quad   0x95a4e15c2d1db112, 0x7c4df8e214bae166, 0x0000000000000090
        .quad   0xbbf50f8d39a30718, 0x12539406d05a2d46, 0xae63cac595bc3714
        .quad   0x0279cc2293cd879b, 0x104ce9ca5645d5ed, 0x43b99393ab159913
        .quad   0x50c521396425269b, 0xa8965cd57d3a224b, 0x00000000000001f9
        .quad   0xb8457cacd1f1538c, 0x7e5ab75dd4cdb684, 0x05d5eb200045bae8
        .quad   0xe5a0ad61962801f7, 0xedcd7c681f5766e0, 0xdd726f9568918526
        .quad   0x1149f499720851d0, 0x3e2b9a48e1df6f27, 0x0000000000000184
        .quad   0xb2b80648ed93dd44, 0xa8a5872abb8a8de5, 0xa578c71ebb031119
        .quad   0x8ce1da9bcd90fc81, 0x56a02735c224914b, 0x8b28d0d2d5fd053d
        .quad   0x7cb1251b3786941e, 0x4e81f30169dfb2a1, 0x0000000000000094
        .quad   0x5893baefdfb36cf3, 0x81ef52b80cbf6aeb, 0xa100f6aed67cbace
        .quad   0x55b3589ba9b938ee, 0xa3f11080bb09b408, 0x3534ddc33b2c3d0d
        .quad   0x161e297b9a0a6700, 0x641eb121b7082692, 0x00000000000001f9
        .quad   0x9c20d9d456c0e219, 0x6ab1b576a883c46a, 0xebd5fddb81864acc
        .quad   0x5f377189d6dd0151, 0x22598c9efdb3fee1, 0x1f07e1113be351c3
        .quad   0xb9fcd30b6dfc4392, 0xf5ff9b8f0ba7b14d, 0x000000000000017e
        .quad   0x897227b8af9c7582, 0x40a508babbcb4ea3, 0x8d907c9b7643fec2
        .quad   0x22e1a9dd7d2ab91e, 0x641ba6280b0f3c8e, 0x25a167edc6fd5c0b
        .quad   0xe98c13c56dac040f, 0x6cc2e1a8dd3ef52d, 0x00000000000000ee
        .quad   0x6a49bed94a652cd6, 0x855d6f113fb52f91, 0x9b200c6c983a4c2e
        .quad   0x61cd03880c4d5ed1, 0x446b02ed3f6b27a8, 0x761fcc3dd07db2f8
        .quad   0xb2295e496e90ef5d, 0xf1185a6930aec3d4, 0x0000000000000160
        .quad   0x15f8e1bbfbed7152, 0xf801fa7ffc360f71, 0x36718358fc5b593b
        .quad   0xdf5eba3d4f59dbbe, 0x16e03596a422191e, 0x37ef6feb95a0a3bc
        .quad   0x2ce49144131837b7, 0x2f0d47bc28cacb5d, 0x00000000000000c9
        .quad   0xb6e407124f004565, 0xa835e3288781a17c, 0x22981682a26d1300
        .quad   0xb66a0ba5bb264a88, 0xd6de620d181d309d, 0x798aef96621b44ac
        .quad   0x6a64a4c0cc7f77c6, 0x0b89dc8fa04dabc1, 0x000000000000017f
        .quad   0x0ccd190ac88834cb, 0x65665bcccc6a812e, 0xfd4eac11f8e7e48d
        .quad   0x0415cf29925fd60b, 0x13ce015f17660dbb, 0x104563e1ba574cb5
        .quad   0x85ebb9ca4da3572a, 0xb4fe29a6d3c082a9, 0x000000000000003a
        .quad   0x2aebdffb61425cb3, 0xb17e6366be602932, 0x67cac1fdb66f74c0
        .quad   0xc1b8488bfebbe06e, 0xa0bbc52412ef8cf9, 0xe584314211507188
        .quad   0x80cd135a0737e9b8, 0x73fea1f929589dae, 0x0000000000000125
        .quad   0xc52460a71c1e3ee9, 0xddc0962566339a6b, 0x10b75e4f288c4b00
        .quad   0x8d5f2b0abc926fcd, 0x12a3a7b6b2cad17b, 0xb2144c8ef35ca5c7
        .quad   0x13da96217325b2a8, 0x4242f8cad0d9047e, 0x0000000000000122
        .quad   0xfe406b20fd3670c6, 0xee96277c8de48901, 0xbe1a6373ff315ee2
        .quad   0xe0add0621a397c16, 0x6447f41b531676da, 0x1bf0db091a909474
        .quad   0x9613d0e65383cab6, 0x611f52454dc29f30, 0x00000000000001c2
        .quad   0x47f04bfa13bbc289, 0x004eaf6c36a8f448, 0x44c21547da69f886
        .quad   0x1d1304675e267e89, 0xf4a2c6ea99ee77dc, 0x5295d27719ce4484
        .quad   0xda029c1438f3333a, 0xdb2f38c021fb9732, 0x0000000000000172
        .quad   0xc9866554874e1031, 0x98503b011c5d9734, 0xba5be34c785befc7
        .quad   0xabe0836a1cc3394b, 0x13d8140779d6665e, 0x60926990e297411f
        .quad   0x257d490a6ad58d04, 0x51fd94a170b1c067, 0x0000000000000009
        .quad   0x28ea1ab3e52b419c, 0xd07bd918146e92a3, 0xbd6b12f1669d8a1c
        .quad   0xfa9c15fdec44a478, 0x3a7303bbb83aa298, 0x234851783b6cefcb
        .quad   0x05aa463bde40136a, 0xb049f1593eccfdbd, 0x0000000000000024
        .quad   0x0034087a9e4be0de, 0xb4dba65fc875a94f, 0x8e81705ef953b2ea
        .quad   0x64cfed87c6f64693, 0x780f41aa62a822f6, 0xedb7a159fe529c54
        .quad   0xafc97211faa2d762, 0xef01b600d0f38ae1, 0x0000000000000056
        .quad   0x9393a658f960013a, 0x57cd214cd7bd07eb, 0x0217c0a2d1fab101
        .quad   0x2d65ff219b71dc5a, 0xf8f87ef7ff3807fb, 0x49cfbdc7e694f2de
        .quad   0x2f711325a1427d9e, 0xbf8f98d741f3daaf, 0x00000000000000ef
        .quad   0xea6a9581e62e25f2, 0x24c100aa651e013a, 0xbc5823a4c5e51866
        .quad   0x28a9578ea9fdb573, 0xa08a25c9005ae16c, 0x50a43b5e788b8e82
        .quad   0x6a3896f2d547d6c9, 0x72e25e65b8c80a1a, 0x0000000000000168
        .quad   0x225772d9bbe31e97, 0xf2153b29b3a324eb, 0x274c214ac966b41e
        .quad   0xd0a1e48f1a4bfa18, 0x0edc7f2f299fc490, 0xc4955156f27e63bd
        .quad   0xf3eda0e10d480fa9, 0x2cc6fb6c1c961d04, 0x0000000000000005
        .quad   0x1b13dcc66b2cae68, 0x6e27035bd1f0c518, 0x18e5a3710534ba93
        .quad   0xd79f8ff1e609d38d, 0x14758a55f2c54184, 0xc3acd21feb1eb1a2
        .quad   0x8db26f0ace6f4f48, 0x56a532c77eeeb008, 0x00000000000001fb
        .quad   0x4198337134c6cdf1, 0xae69b1f7ac3f5a02, 0x9ae3a054195a6944
        .quad   0xf08df2d1f9e97e23, 0x54047f226b8cca52, 0xfc01f9c24572859c
        .quad   0x95462c92d50c4bc1, 0x4afd2485caf84811, 0x0000000000000069
        .quad   0x11e5d61eb2779a35, 0x2f15a3def78445be, 0xd9aee7a351ebad7b
        .quad   0x00354554799cb9e7, 0x5dff1104422757ce, 0x2ef9cc6663b3eca0
        .quad   0x2e4b61124c878082, 0xc175d04bdef8498f, 0x00000000000001db
        .quad   0x0f1ea74b93a25bfa, 0x5f9713205259dac1, 0x58cb22d648165541
        .quad   0x30360ac1ba1afc00, 0xc50feae3b2c32d23, 0xbd55f4f2b6f4dafa
        .quad   0x776c16467c80972e, 0x4fc11bd885be6352, 0x00000000000001ee
        .quad   0xf3f0c9c57ddec1f5, 0xe3dda2d12b03fe0b, 0xc331cc6b35493cfc
        .quad   0x89b60560f9ec3652, 0xad1ce62fd1a7397b, 0x423a71a6d32dd8b5
        .quad   0x6e16fe4aa6772f5d, 0x05b120a4ae2d8186, 0x0000000000000023
        .quad   0xce3c16fa1a1e4196, 0x3dcb33c22cacd027, 0x0e7a6f25f364781b
        .quad   0x0478da87b2940615, 0xf16e77297190f9df, 0x2c153349e4f6a650
        .quad   0x9b42f1e06db22f5f, 0x19edad69d6d6f1ef, 0x0000000000000087
        .quad   0x6f3721b526d30cac, 0x7320f3b15873f6a2, 0x6bfee339f77f3ddb
        .quad   0x4a9b4de9887d07bb, 0x940f65241ce78da5, 0x3491db36785b3b74
        .quad   0x282cba5743cfe227, 0xeb4f498f7b6a8e38, 0x000000000000009b
        .quad   0xcbe8b5d3dbaa7a88, 0x6b89a5a8000fba3f, 0x7993f227bffafab2
        .quad   0xe09eaab395d1f5a0, 0x898b9deaace1db71, 0xa1ffe9405292a1ab
        .quad   0x05b250d7f65afd85, 0xdc722f2df815d94b, 0x0000000000000173
        .quad   0x913ecdd181f127c5, 0x22cb292634713c46, 0x53f440e8a7d5aaf9
        .quad   0xdc75c659d7028645, 0xb54e24966bb2dd40, 0x49e6fa3300f6dfbb
        .quad   0x254f6dca19c1d6c4, 0x94a25f4d91c69dec, 0x00000000000001fa
        .quad   0x3ecf4a9f1a9aeca0, 0x4dc9a15444fa5055, 0x1742f4bb1db2b8d4
        .quad   0xef2d8db2a3015b92, 0xd83071c9c38e556f, 0xe91654ba4e66ea75
        .quad   0x616329ebcb202a44, 0xfa9290ff3cc58048, 0x0000000000000132
        .quad   0xcde5f1fb911c4ffa, 0x893b6d94b801c5a5, 0xf27e280a75ba6268
        .quad   0x97b63a851d848146, 0x4fb84bf3ea8b9711, 0x76fd4206dd33cc92
        .quad   0xdb4f8b2914cf2b16, 0x6722f46808e75b27, 0x0000000000000187
        .quad   0xc55d2b1f1f50ed52, 0x560c0eb41bca5eb6, 0x1378c6afb684fc50
        .quad   0x59fae3f464971451, 0x973d9a8250853189, 0xd59d5b65b64bf2a6
        .quad   0xc56e548e0bc6deed, 0x4359f7b15d3bfe7e, 0x00000000000000ca
        .quad   0x43ec8aa9bb8d1ede, 0xb6d1118ac1192cc1, 0x4947ad5ae48e11a1
        .quad   0xed633b31e80a6768, 0x6e6b03fb45cc8c44, 0x3e26cfdecb02c37d
        .quad   0xf1727ece4aca4cfd, 0x143cbdd5fce99512, 0x0000000000000069
        .quad   0x7c58f029b4ff5ae4, 0xea426d7ec924764a, 0x630a0774daadcc20
        .quad   0xbac61df7a78883d7, 0xcc00e0a917dcd1a4, 0x5c913f273ea5fe1e
        .quad   0x217a211abf697ce8, 0x63cd5ad14e414885, 0x0000000000000026
        .quad   0x751b10fa4049b87a, 0x9cdae3f5f326ba7b, 0x3a6e4838fa981677
        .quad   0xdb12331d5ab3b7d5, 0x6ad1f71734352bd0, 0x8ba4215d62bc554b
        .quad   0x67b5cbccc19c2952, 0xfeee130467f1d463, 0x0000000000000078
        .quad   0x8c03c3896adf538a, 0xf50155fbfdde4140, 0x5e9086d026cb6ab7
        .quad   0x97af475d6a1d2cf5, 0x41e01fc519d5e215, 0x9408ee811d77b2a6
        .quad   0x96534d8f57dea01c, 0x9a4714ff2306267e, 0x00000000000001c0
        .quad   0x35d6dcc9b4a079de, 0x56cd22f66d478ae8, 0x51fe980d0577fde3
        .quad   0x63537e5a8a5d0b7f, 0xf9c91fcdf6ba2e74, 0xd43d3c69fcd6ca65
        .quad   0x6e2a95b12febfcbe, 0x434442f0da43005c, 0x00000000000000c1
        .quad   0x4eb94e32196f4f4a, 0xb1a16529cf3a3a39, 0xf72640a0a7cd9e97
        .quad   0x64f8f5ad61fc634d, 0x0099212a3a9224ac, 0x37e7021d54294748
        .quad   0x73d7279f639f41ff, 0x4cb0b78ffd4e579e, 0x00000000000001aa
        .quad   0x9a736cda128fdae6, 0x8dda365424052eb4, 0xf37a3e2c382f400d
        .quad   0xe1ad65ef60ab8e04, 0xdeb700e37b965d5b, 0xe6f11997940b6769
        .quad   0xc23a3d2b4720a4bf, 0xa23bfda6cebaf7c5, 0x00000000000000bf
        .quad   0xdab7e04f5641a611, 0x79d46c279d1af8fc, 0x235afa2ce48f811b
        .quad   0xc806ff2d4f0bb493, 0x8914e5dc552082a3, 0x7af5ffc0ce14a015
        .quad   0xd71ddffeb0935ec5, 0xdf77ae24d6e146c7, 0x0000000000000040
        .quad   0x4e800c18bb1c8ec2, 0x207ce07e9558b588, 0x58fd7e43637f0e8d
        .quad   0xaf3a089ad15c0037, 0x6c87835de7345821, 0x002bd961b56651a7
        .quad   0x08afee0243a72e74, 0x40ce73e49f787301, 0x000000000000007b
        .quad   0xa0b124cfffbab50e, 0xa915971a312c5893, 0x3b5f04c8f1796e29
        .quad   0x49b20f3d09e8f612, 0x4ca4eb2036acc2a7, 0xeb30d817b4438283
        .quad   0x0a9ff23eb4eddef5, 0x972ad2041d344914, 0x00000000000001c4
        .quad   0xba08d4ef8685bae1, 0x85e151ddb1034a40, 0x4fe3588208f16a65
        .quad   0x74c0936adb63a896, 0x7ed5eb81ebb6a820, 0x253cf41b15b738f4
        .quad   0x990bca43bffc5ed1, 0x4b0f8a84250c12e9, 0x00000000000001fe
        .quad   0xedc9f2a28ef04907, 0x584a070b27f1c928, 0x6cddfa0a5829f2a1
        .quad   0xdc88fbac102cf61d, 0xc98a4531c5c3139e, 0x8719996fef98a29b
        .quad   0x5031e55b195a60ef, 0x4b8ed878caca67d1, 0x000000000000012e
        .quad   0x1fa95660a02daa6a, 0xf1d9eeaef9c907df, 0xdf7858d7562f52f9
        .quad   0x9128c169140d6592, 0x4010b5c5b639ffc4, 0x9744291463d60a28
        .quad   0x668f19718613bb72, 0x90cad85e301ef73a, 0x00000000000001e1
        .quad   0x1a73ab1ed7697b1a, 0x51e36a085621aca4, 0xf93b86263442011a
        .quad   0x4b3b596944659e5e, 0x845977c0e88bd698, 0x17cf8ab812a8b8b4
        .quad   0xa9bd811484bc1040, 0x535f140b41ccd5e2, 0x00000000000001dd
        .quad   0xa75421fa87485bce, 0x7b682e1c6609d36d, 0x905e7905f09863e7
        .quad   0xad8db2caa0bb3f90, 0x3965231539d7c191, 0x4cac7a93aa06f586
        .quad   0x6772085802f23928, 0x7c6b6a946ba72c1c, 0x00000000000000f6
        .quad   0x2655faca06237968, 0xa757a2882b71b1b5, 0xf52f58cd9152c88f
        .quad   0xa464bb8ca5151fb7, 0xf988b9081e7809d2, 0x1df53527c9a928e9
        .quad   0xbea45ae72885315e, 0xaca5d63a506fa452, 0x0000000000000192
        .quad   0x5d88038629037505, 0xebd04efc3c130067, 0xaf788cdf4614fb5d
        .quad   0x4508a468ddd7b11a, 0x62d22a4fd627a75c, 0x713f080b7b18003e
        .quad   0x37e3fa573988cf97, 0xf21e1864c75e5121, 0x000000000000012d
        .quad   0xebc80392d7bb67fb, 0x685f46560323751d, 0x10e0bc4b85b029b4
        .quad   0x782417b278c5c484, 0xc7f9fed732b04f2b, 0x9e75d0053510e786
        .quad   0xba85b1bad9664ebe, 0x9aeab8616e69e167, 0x00000000000001f1
        .quad   0x0e2e33eba22baa0c, 0x4609748dc77de628, 0x6b15eede2e1303d5
        .quad   0x52450534f40f458e, 0xbdbb7b6623933c34, 0x103cf0ee08560260
        .quad   0xb49046ac3003750b, 0x7c7c80f61de81041, 0x0000000000000005
        .quad   0x9c326b35e5feb0ed, 0xbfc69e13ff8b8a6b, 0x0def4eb41c6f4eec
        .quad   0x61838cdc532b2946, 0xbe1a24809f6c3935, 0xdcdd19692457276c
        .quad   0x6501c3375a5d73ef, 0x5bbc427a44c74ab7, 0x00000000000000b8
        .quad   0x9cc7423c9dc53f2d, 0x64ecb598cf8625b5, 0xe701cc1eb4c72a11
        .quad   0x80496b465130c93d, 0xbd5e4ad0409f6185, 0xe231c60d349c3477
        .quad   0x18e4f25c7d62e072, 0x94865664969cfd8c, 0x00000000000001c6
        .quad   0xdc8d0524e44653f2, 0x821141a385689ba4, 0x27377af5f1f1b3d3
        .quad   0xfab0fe302eb12e0b, 0x06be8c320fcfc17c, 0x8b388293b8667c08
        .quad   0x9c07f7e4a741dde6, 0xda9d880b0c25dbe6, 0x00000000000001c2
        .quad   0x7e5fc1619e51ec9b, 0x38f2ab247fc5b2f1, 0x418c87059cc158c5
        .quad   0x27f68ac0740fb4d0, 0x1b12bab5ed616e1f, 0x8b45185be83d8259
        .quad   0x45bb567387dfed9c, 0xd6c1ed14f54b6524, 0x0000000000000043
        .quad   0x2f2019318798cbb9, 0x009370a33ad566f1, 0xa1beb3b02a79708b
        .quad   0x61ce1d9d6b89f71f, 0x087723edb598f5ae, 0x68be7be6e64230fb
        .quad   0x8bb2336aeb6610d9, 0xf7a862abc94a3376, 0x00000000000001fa
        .quad   0x7518765fbb58ed49, 0x0c1220b59a0bac51, 0xca60557b57c08e5c
        .quad   0x6a50cd3f0040f498, 0x6cd464927d8b6d6f, 0x81892f30eccb8ab4
        .quad   0x4c9aa0e3101c3cd7, 0x055eb4d4f098ff7e, 0x00000000000000f6
        .quad   0xc2c56ac7b46e86f3, 0x091c7fdca966fa24, 0x5d5e2adc96bd8fea
        .quad   0xe2097e9fb2a5e5b8, 0x2740d43983ffd928, 0x6f5f8e33122aec81
        .quad   0x16d5693ca932776b, 0x19ed6f403c56cdeb, 0x0000000000000159
        .quad   0x4779b34d1d179fda, 0xff4edf201d62ca87, 0x636590f466383dbf
        .quad   0xf81ca2ce87c06609, 0x3caa306dc19e3c65, 0x11e3f0a42f2659bf
        .quad   0xa3433c53f16296ef, 0xef86686aff913d13, 0x0000000000000172
        .quad   0x56fb024ddecb3d21, 0x3b221fb9b797f298, 0xfffd771c7423b0d0
        .quad   0x3c674ad73fd4b2c7, 0xcf1262a781284a7a, 0xedba9e8fcdac121b
        .quad   0xf54654d9557351f0, 0xf87825e0fc9bbcde, 0x0000000000000123
        .quad   0x6a33da4255b7ec86, 0x36a9ec719d829d2e, 0xff2cf2bbc133b344
        .quad   0x05d4cb2aa1c51a4d, 0x50da3ff6d5c43ad8, 0x277c02614e0ca238
        .quad   0x918087a5a591f310, 0xa810c49136403d95, 0x00000000000000e1
        .quad   0x4bb99105ba1d1b70, 0x052f0a2ea92893a8, 0x1b5398b9ca389452
        .quad   0x7fae0502cb0908aa, 0x2b1567a3ca675891, 0x8cb16239f5eaeb93
        .quad   0x3964e7668819093e, 0xe982fc53fb05304c, 0x0000000000000015
        .quad   0x58f992a5afd77319, 0x60452c98d8b06a6f, 0x20e5c8669ac1531f
        .quad   0x9fec1c1a95c08c20, 0x5d30b3db070b239a, 0x749d052968fc9c0e
        .quad   0x0ad37a78d7aa4162, 0xc82bc44c9bee2b27, 0x00000000000000b8
        .quad   0xe64712c9dd3d57ed, 0x1ab7efeb59bc8ade, 0xffd7e03391b094a1
        .quad   0xeeef7d4de7bfbcb4, 0x36d89efee4149c21, 0x9853f8742da01da5
        .quad   0xebc189e366c6a3ef, 0x2d93774285d539ce, 0x00000000000000da
        .quad   0x2e9fa0f62a048932, 0x5cff86dbbeae24fd, 0xed04d9ea9ae79482
        .quad   0x4442bbdf3f82e8da, 0xd7e06218513b8c9e, 0x640930bea95a9c87
        .quad   0x549cbf29c23f43dd, 0xc4da4699c0617d7d, 0x000000000000018c
        .quad   0xab03ff0ff8b948cc, 0x048f4e4d06932375, 0x2940cfcaa029c2f0
        .quad   0xd9aa845fa45ca5b9, 0xf4e2e4b81f1fc6ef, 0xd2bdd659f16be71c
        .quad   0xdf53ad801c6c879f, 0x496297c929dc2908, 0x0000000000000018
        .quad   0x5d64c4d5972badc7, 0x4ae780811fd5499c, 0x3400b26f186d70a9
        .quad   0x5865ad0510888db8, 0xaaa66bb41bb97838, 0xd0524b8cea7c0ab4
        .quad   0xef77e6a7cb24bf8e, 0xd9fa4c76b1a8423f, 0x0000000000000034
        .quad   0x8f33b00b46ee48bd, 0xc312de899c2bff76, 0xa750cbdeba10883c
        .quad   0xb40d07b745d0a26c, 0xdcf90444e5e21449, 0x75483f74a95abc9a
        .quad   0xe6fdcfa50f5f9e9f, 0x558a52121ab803bf, 0x00000000000000f1
        .quad   0xef54b603df2cb464, 0x41a00fbb0c0ee9bd, 0xeb560df05622a766
        .quad   0xd8e48f97e3c916cd, 0x3e2c7a877c0a8d32, 0x702b20f4d3e8feef
        .quad   0x689fa79119ecad96, 0x805f48bf4f2d9875, 0x00000000000000e9
        .quad   0x4a30d9fa93f98d79, 0x24022caf736f7f58, 0x073350b627dd4736
        .quad   0xbf584f45280d911f, 0xe09a49b5695f28a7, 0x010ecddc8f6d3892
        .quad   0xfd5a59583c3edd2a, 0xdf5ca6b467a28135, 0x00000000000001b3
        .quad   0xdf0dd49ec4edf44d, 0x9714cb0728e0692c, 0xa3fc3d73614f2723
        .quad   0xce0a75b7a1f2d06f, 0x29af5f3c317548dc, 0x5ca6cede9c81756b
        .quad   0x863b31d1ab3ce515, 0x306407cfbc1768ad, 0x000000000000013c
        .quad   0x702e2ee817cd4bf4, 0x9efe18fe9baa9a7a, 0x82b61968409ec3d8
        .quad   0xbbcbd527fa57a289, 0xb823de9fbbb49427, 0xdccc12e831e2ba7a
        .quad   0x009e97d714bf321c, 0xad1db8d52bac365d, 0x00000000000001c1
        .quad   0xa3ff0e2e0673eb37, 0xa0801f3a504328ce, 0xff33dded8dd50bca
        .quad   0xb64a366f629d98a4, 0xf5f6ce56f4e38733, 0x2a1ed23cedce8233
        .quad   0xbb3d6d5c3827478a, 0xa603a554d638b749, 0x0000000000000129
        .quad   0x9e7c2ca2f144fb83, 0x342098bc1fae7ad5, 0x4ed2b829a9ccd9c6
        .quad   0x94057f398fd30327, 0x835bd27d023b29a1, 0xdf08a860728c138d
        .quad   0xab0f26043a38832e, 0x293cb00915f978ef, 0x0000000000000048
        .quad   0x2f0dc023493f6e57, 0xa1bb717870351374, 0x96b1895f19ca71eb
        .quad   0x3ae117fceb8eecb8, 0xe47e33d939199e11, 0x7b787aee15ab8b96
        .quad   0xec96cdd72666e37f, 0x3a5a562ef24858b9, 0x0000000000000093
        .quad   0xf7c587eff13593ba, 0x457c6f878ccd5ca4, 0x16764ad58396554b
        .quad   0xa367d81b7368d13a, 0xe16d7be8b864bbf2, 0x22d24c2215d1cc79
        .quad   0xa84724e8eacfd910, 0x822a13d088df0509, 0x0000000000000055

// Block 2: 64 entries
        .quad   0xb4844bba2c6aaad3, 0x155697da08f5c257, 0x90b705d200493201
        .quad   0xb03680213997b78f, 0xa7fd0be3c765ad41, 0xc10592f46ea2433e
        .quad   0x6046ec72c275e80d, 0x73277d399bb24034, 0x0000000000000163
        .quad   0x3776c2bc33fbdfd8, 0xc7c559245e9aff03, 0xe6f0df851ad9ad95
        .quad   0x0e7b6bc5a05e6a3e, 0x1c43c9113ec259b6, 0xcab090e7ad1b9c7e
        .quad   0xa6187f1e97e5061a, 0x77d4d0829b761e38, 0x000000000000002c
        .quad   0x1f98f01ac2b697cf, 0xd15b331715d8f342, 0xc9761391db5723e1
        .quad   0x471a22355f9efd8b, 0x39fc7eb3efa9d9cf, 0x1a9ad7ec1bd4e936
        .quad   0x393af9f4fada9c77, 0x27e86087a357e428, 0x00000000000000b9
        .quad   0x5305e16cf827cc71, 0x6e15413c62919f5f, 0x68588b4c36e7e7d7
        .quad   0x0b3eb88a5a76eb6a, 0x9550b9b4abbbea0c, 0x3b6fb0fce60775b2
        .quad   0xa4629628c63d882a, 0x8d5e2d06deb35694, 0x0000000000000051
        .quad   0x3777478b79107560, 0x73c35761db7aac57, 0xf31c4e8827ea197f
        .quad   0x5242654ff91b38c0, 0xdfe35cbaadc4bc30, 0x347ba0ea7f01feda
        .quad   0x41ff6359a76f7e07, 0xd12cf1f71f1e4e3c, 0x0000000000000144
        .quad   0x8faad66c985c8459, 0xa502f290f25f1040, 0xb675274392a7b36f
        .quad   0x97e85c7390e77153, 0xaadf9832f04d08a9, 0x69089c29663b93c3
        .quad   0x197e8e334279fab9, 0x147002eef0117208, 0x00000000000001b7
        .quad   0x9a73d2546125ce9a, 0xc683c2274bfd25bf, 0x5262c7e439dd97b8
        .quad   0x2fa39e965564cac2, 0xbd30d9b2e8720b50, 0x1e29b80a42bd1aa0
        .quad   0x3be3caa3e815afcd, 0x2688017ed3c87830, 0x0000000000000151
        .quad   0x772d332efd8677c6, 0x7356882f6b86f14d, 0xd0eaaf043db5fe7b
        .quad   0xf763b8404bb8e12f, 0xfb4a9f636f519d3a, 0xf1e4ec7be46fba0b
        .quad   0x1555e63f8fc2e92f, 0xc8e572b333526fb9, 0x00000000000001bf
        .quad   0xaca1e20b1ee00953, 0x009864804e8022a5, 0xbbadd0f276f9f0ef
        .quad   0xa2c977d5c3f1c1dc, 0x576129469873648a, 0xdf4d2b3261f4b7c4
        .quad   0x546df0aa84458193, 0x8d96a95ce10b5d8a, 0x00000000000001f4
        .quad   0xcee09d2f163c7b04, 0x5adf710bbd5c2de7, 0x4bc8ae2b6db172ae
        .quad   0x6e2d0175f1dfc569, 0x5deffcbe2abd83e0, 0xea4d1d7ae1cc755b
        .quad   0x46c987e348deff65, 0xe379094b86fefbce, 0x000000000000018e
        .quad   0x1a7bf29744e14517, 0x096ad10f065a9d2a, 0xc624ae8d3b1e7255
        .quad   0x452f9db2eb5c2008, 0x6915d73632718a74, 0x0d7b13f20391dcd6
        .quad   0x4e1d035a9cfe87e6, 0xd3cfe9c586808136, 0x000000000000010b
        .quad   0xcdfc220d8970fe41, 0x64313733b2e53b95, 0xda95baade69a4f20
        .quad   0x15ff8b2f65516684, 0x1a3d3a40249f3220, 0x5aa0d571ebd35846
        .quad   0xa8acb92887a8da0a, 0x0ca1579840362ab0, 0x0000000000000178
        .quad   0xfe45bd3a41f96fd1, 0x12be3f80b9dd1685, 0x9f1a68dc68cc480d
        .quad   0xc00826af448f5ff5, 0x396f7bde17278fb2, 0xc9aaeac3194cf431
        .quad   0xaa93f2a9a06f0392, 0x0814ad8cc9a7f28f, 0x0000000000000031
        .quad   0xb898cf649509b0c5, 0x1683a2812ff46896, 0xd87c96a11d158349
        .quad   0xb290298a9ecffb3a, 0x63f81e2216ff6ce8, 0x55ab01dae7c71f6a
        .quad   0x6aeaa54ecc3fa539, 0xad08a9e7369b5c59, 0x00000000000000a8
        .quad   0x29724c9be06705ba, 0x370103cd452a233a, 0x32521ca92103cc7b
        .quad   0xceeb80afaa3d7058, 0x44d619d5377f7f55, 0xa48619374ad25d1c
        .quad   0x12a875f959e3cda4, 0x96893c93c84e96de, 0x0000000000000166
        .quad   0x8fa116b62d2d8834, 0xaf8a433370a641a2, 0x3d307399828d35df
        .quad   0x3aeb388d48a4ed91, 0x5465eba78f130492, 0xe70a789898b687bf
        .quad   0xf5474ded4df823c4, 0x32e232fc3f24ac40, 0x00000000000001d6
        .quad   0xb907bab1105efe55, 0x54d4f31ec39b3db0, 0x778f6f269a142b2c
        .quad   0xd0e88fe8fb618b55, 0xe2a5c32d771bb35d, 0x592e7374d005895b
        .quad   0xcf5c78b402cff915, 0x2f5538912a710195, 0x000000000000014a
        .quad   0x25d7e96e59767688, 0x1cab5b8f35a761c5, 0x90c5eb901997834a
        .quad   0xe094b69606972126, 0x8c2dfa1073b1f4bf, 0x40b61f7ec80145c3
        .quad   0xaee6dcd485ae4517, 0x7d6858edd3dfd239, 0x00000000000001d3
        .quad   0x314596d1d76b7d34, 0x790e9a984a7a6846, 0x3093db3463dd6cc2
        .quad   0x1b9edc8328b8ab18, 0x2a4d8b7148382758, 0x19a23fbe9c89c76f
        .quad   0xdaa0bb9c05f244d2, 0xd5b8f11040b42890, 0x0000000000000023
        .quad   0xf55f1e2a30625e1f, 0x82218665534fecd1, 0x3e068b8db34e2b55
        .quad   0x4442189924edd3af, 0xe9549f8ed60ec686, 0xa0b2ca3a47a639d9
        .quad   0x3f6f53c1b5be9e3a, 0xa462d8bcc346207e, 0x0000000000000022
        .quad   0x3f6bb62b859748ab, 0x97c042a24271a8b3, 0x51e002a05db478d3
        .quad   0xc675ea19cb55389e, 0x3399943ebd8645d5, 0xc5c2881bbdeafbd6
        .quad   0x31ff0ffee62f0c5e, 0x07e40f509519e0c8, 0x0000000000000100
        .quad   0xa3479800b9452249, 0x0f3661cabbd5a85c, 0x9541b7ea8b7f24d4
        .quad   0x87aa17631e1be114, 0x42e5bcacb420c4e7, 0xb16847590357ed03
        .quad   0x312ab9a715cf8692, 0xd4f03d3b9012ccce, 0x00000000000001ac
        .quad   0x29afa84cdd023235, 0x5350acc25c5f28cf, 0x4888c0204114159d
        .quad   0x0497e77aab1d668e, 0xeb862d65563c9269, 0x7b4a426b9fbda79d
        .quad   0x819bcf428c6a913e, 0x95c9b72ff3a8d2c9, 0x00000000000001ca
        .quad   0x7768334f9c16169f, 0x469cee6f385d19c5, 0x1c0032a49155ca95
        .quad   0x8f6f914c8ff34740, 0x2756b57b766ae2b4, 0x0bee3032e4c4b750
        .quad   0xa4f007813b7c517f, 0x8748aead6229ec3e, 0x00000000000000df
        .quad   0xc6790c32a6515c87, 0x3cd3de22b6cfcd81, 0xb465a636c21ff979
        .quad   0xd4b5cd7eee3aba1a, 0xa1b2eb80a6310600, 0x3e7b7a6c4eb0ee35
        .quad   0xbaea4bc9cf0dfb18, 0x4fce5579c175f52e, 0x0000000000000072
        .quad   0x0ec1e7ba0a853fbc, 0x98b85254aeae20ed, 0x9769bf7e80bcf53b
        .quad   0x2dbff31973dbcba0, 0x0dd4d7442631fbd1, 0x037727a552b0f60d
        .quad   0xdef97cdf2d55019f, 0xc0b956fb40498cc9, 0x00000000000000a0
        .quad   0x7326017dad7aadb2, 0xb29fc5ac59f53083, 0x05c7f9e3c3cb6c53
        .quad   0x7fb07e130100d667, 0xadb6b43f3ba71962, 0xb979c6e285df6837
        .quad   0x34e2642c08728a8c, 0xf62da69833409741, 0x0000000000000177
        .quad   0x79e30dc3afb608ca, 0xad2f7c39838fa530, 0x27a06405d5abc5e8
        .quad   0x9efb610e2628b0c8, 0xa511e47c5f8accb3, 0x46d3615261671d6a
        .quad   0xffe9e441a22ac003, 0xcace07aadd3e4f47, 0x00000000000000b3
        .quad   0xe4552d511b56ab3d, 0x894d9b673c0f08f1, 0xe1871459b6a9e734
        .quad   0xe4755a5013f30606, 0x0cd8c8e7cf478098, 0xe5220dc82899a213
        .quad   0x5222a93c2d9be524, 0x8490a633fe6681b2, 0x00000000000000cc
        .quad   0x89a850dcfb6b7426, 0x784fbf66d1878b31, 0x5cc3559973b05bdd
        .quad   0x3a0ccb8b0c883ef4, 0x6cd79f29bc952971, 0xcc82d6f3b7426a7f
        .quad   0xb51fc94450913c70, 0x0d9922fd1a4a84b7, 0x00000000000000e6
        .quad   0xe04b0b15e4f55e7c, 0x0c4608d6a565366b, 0xa67f53d1e98dbf8a
        .quad   0x9f450a2a5aa6ccff, 0xd533fcae95ef44ce, 0x14df9571d7ecf2b2
        .quad   0x23e661a651c1f548, 0x1436b4b93e7484ae, 0x0000000000000102
        .quad   0x8d91ad9f1df76c7f, 0xb368adeb3e005033, 0x19292b58e5bd2a11
        .quad   0x939f00d0e3ce52b4, 0x5b2d60d0b6cba5c0, 0x0fc2ed9d0842f54a
        .quad   0xe8d70f2e086311a3, 0x983c58a201b2cf9a, 0x00000000000001b9
        .quad   0x83fff2d8bbef7d69, 0xa6ec6c9a725a8828, 0x314a467a44bcafb3
        .quad   0xc0ee5d0f728f3510, 0xc062b90b6b88314c, 0x5fd9405ed6fb1040
        .quad   0x089aac31c230a26f, 0x4d5d4724ef39b774, 0x000000000000009a
        .quad   0x9ffbbea7ca7bc549, 0x948fe58896fd7603, 0xfcc6127662cd17c5
        .quad   0x01b4563dc60f9473, 0xe759cf39c71695a0, 0x4116d0423ff2e317
        .quad   0x32d4d1c36f916515, 0x68363d5a583b41b4, 0x0000000000000021
        .quad   0x4af08bb5823d3bc0, 0x379a54a641e430ba, 0x696f8e9db0d65b26
        .quad   0x688a33864b48ece4, 0xaa293c9d39f0f46c, 0xbc90c9bd81ad8c5c
        .quad   0x00d23d87f442795d, 0xf6d9867f2f3930ea, 0x00000000000001f1
        .quad   0x6b7194971a0c526b, 0xc58af904d487b56f, 0x5c5fd95399eb65a2
        .quad   0xc589ff126c15b838, 0xe719404a097119bc, 0xff6e70fea3f97091
        .quad   0xc002edf50d02a402, 0xf6ffe8400f26d587, 0x000000000000011d
        .quad   0x0e9eb634fd150da4, 0x993a9e9f13a99cc6, 0x7a2c877f3e6b7410
        .quad   0x0207e8e7d55f61cd, 0xa0573b6bb67c8afc, 0xf1f71aab24c51c0f
        .quad   0xe7044b2bcb3ce1ae, 0x2caa386cae42f595, 0x00000000000001ac
        .quad   0x6007623deaaf7dbf, 0xc8357bcd891b68d9, 0x2ab5d4ced34ad8cb
        .quad   0xca09cec4daef1554, 0x45e05f55f9587225, 0xf0073a362135b765
        .quad   0x11e4b87a614e6b65, 0xd3e8c440e1606ff3, 0x000000000000017f
        .quad   0x1b7d1ce86d6940a6, 0xc3975c6f1c0cf928, 0x9d94cdeb39613538
        .quad   0x45df4fe093056151, 0x3c34b9820485cee0, 0xc524662f7c77ca3a
        .quad   0xce36be9e00a5570b, 0xfa1bad3aa613c19d, 0x000000000000019a
        .quad   0x81c23350badf3895, 0x13f5522c2dc200a1, 0x032d0930f0808bf5
        .quad   0xba1575121c93a89e, 0xcfec97f94c462721, 0xcd95554de580c4be
        .quad   0xdb2d04e0d901092b, 0x463c0d2d42501df2, 0x00000000000000c4
        .quad   0xcc4af6f3286538bb, 0x614472e465d23463, 0x853f4ea4ff010b8d
        .quad   0xf29e03c9966298cb, 0xbd5e3ad44ced9e0d, 0xe293260efb28e747
        .quad   0x2a5c27f5274c07b7, 0x5bc29c454225b291, 0x0000000000000061
        .quad   0x00b6cab93fa37dbd, 0x3f33977ae0b28252, 0xd01a967df5db8d5c
        .quad   0xc9c6e103c4261c40, 0x47ab1bb9e9cb927c, 0xe06ea0ae540f1165
        .quad   0x709465eb924a7790, 0x53ca3282cb4ebde2, 0x00000000000000ce
        .quad   0x42005bec848f7a71, 0xd846b002454ecf32, 0xe57e5665f5919ca2
        .quad   0x6bf42e28f7964d1a, 0x59d6e593aa45bd53, 0x333a19513bae59ea
        .quad   0x9f466e0262f8701a, 0x213a8ef6373032d9, 0x0000000000000156
        .quad   0xf02cf9711526ee55, 0x17c91a270cc165c7, 0xea706fc49f316d50
        .quad   0xbb4563cc4c35e12c, 0x9d2b451371183b53, 0xe2dd19e1deb335b1
        .quad   0x02c7dc80b8a8e02c, 0x2b392c535dc6415a, 0x00000000000000ee
        .quad   0xd05741e5d39ebdb3, 0x2a21e0268d82b956, 0xfebe488b30a08cc5
        .quad   0xb3db37f297ecda94, 0x5ec76e0a3da1c0db, 0xcefe32134999e55d
        .quad   0x8365185fe5d56ed5, 0x59cf2f74c17c92c2, 0x00000000000001b5
        .quad   0x1b9f4e27afa055c6, 0x97abb0db0eca4b55, 0x35d22ad8dca112ff
        .quad   0x4f69f5b7ae20a5f2, 0xaa4b433e413c124f, 0x08ee6333a7949b4e
        .quad   0x95f7e345021c2f3d, 0x8ef6864cb42b1b5c, 0x0000000000000009
        .quad   0x6a32c22aff836355, 0x6b441dba210f8e9f, 0x06332b0779a3624f
        .quad   0xcab214e3d0553f7e, 0xe72629404dd705eb, 0x0b7ae7d6ce117d0b
        .quad   0xb3ba8674ddc641b7, 0x49111e699d053fea, 0x0000000000000180
        .quad   0x9659ec6e1083615e, 0xb5496bb1a1c54102, 0xeb24748e97886064
        .quad   0xebc3bd0a3dbbbd08, 0x063e9b516882b88a, 0x637c22c9507abd95
        .quad   0x335a731a5ffbc2c6, 0x2f4769bfd457d503, 0x00000000000001b3
        .quad   0x817dc4ae135f05e5, 0xdd9a3baadeecbc23, 0xc99a4531dec15b20
        .quad   0x9d94a82104adf814, 0xc59b2abede179776, 0xdbd5a5d15572eba9
        .quad   0x382b2058c0112c1c, 0xb19ebcedac1f32f8, 0x000000000000017e
        .quad   0x633e117ca9eaed72, 0xbd918ca99f7950b3, 0x757cc42e8d37f2bc
        .quad   0x1f2275dc270784dd, 0x96e1881249a4a060, 0xc89b2381c722ca2a
        .quad   0x8d7e67011d7a317b, 0xf2d8986edce5cf6e, 0x00000000000001c0
        .quad   0x19697ca356b47dd3, 0x59485c6cedfec444, 0xbf38de413aa69bb7
        .quad   0x4cdb93f6bcd77ae0, 0x1bfacdea6e8a845f, 0x0d57c72a6f754733
        .quad   0x0bf017284b802838, 0x12dcc54c354a7a9e, 0x000000000000012a
        .quad   0x53edf2921c7fe0ff, 0x4afd148337cb766e, 0x3113a01f994ad206
        .quad   0xdf431385dad29f12, 0x85bbb66eca38f5b6, 0x1ea7b1d11d5b8ea6
        .quad   0xc4d9816db5075dfa, 0x1761f0a944543e1f, 0x00000000000001b0
        .quad   0xdbae7be509111df3, 0x7f283ae4926e3aa5, 0xc6e789fd6a19d898
        .quad   0x6e2407140ebfa52f, 0x10e56e855f42296a, 0xdb6a3c4621237909
        .quad   0xbf70813eed1689bd, 0xfc80972f09d1b873, 0x00000000000000f0
        .quad   0xf0d1869e3841e48b, 0x094db8c6c3dd16ec, 0x8d466aab9ab2f623
        .quad   0xc18440a3efd62e92, 0xb0561c3f3438ccfe, 0x2936660107bae5ed
        .quad   0x49633f299366fea2, 0xc8c7cb02a3dbca4e, 0x000000000000007a
        .quad   0x72eda434309ed69a, 0xb5bed4a2ecd64e62, 0x78f8a6303e084a6b
        .quad   0x685c0c216cbd22f9, 0xb604eb22f15ad199, 0xf5769c354a7a6be0
        .quad   0x3b1bc001fb17ef68, 0xdded48ad5dbbf120, 0x000000000000011e
        .quad   0xb284e1e1d1b5efca, 0xce1c6a6775e1b76f, 0x36ab4a9d6a7954d4
        .quad   0x79ebfaa7657b1adf, 0xd7a99764a4bede77, 0xf02b48e9d40e8d0a
        .quad   0x7d8c9a88bb41f609, 0x91d747dfa4501915, 0x00000000000000ea
        .quad   0x89840604ad3cfcdc, 0x13569a0bf0fcb91b, 0xb3b1b7a696484ae2
        .quad   0xf5e5b70629e42ef6, 0x62aa0448c0aebdef, 0xacbbade9c11a1bea
        .quad   0x10a70b1f424b23cd, 0xcc4272900e6a9b5d, 0x00000000000001e5
        .quad   0xfd9f3531d3ca0e37, 0x3c5f851114ab1359, 0xc4d6c51556557ea0
        .quad   0x1a417361cbf6c0ff, 0x339d039cb13af299, 0xa8be104b073df6e8
        .quad   0x5c113af5d4bc2c9a, 0x687f444446300fb3, 0x000000000000018a
        .quad   0x00b1da0332dba2f9, 0xce7185ad36f7f283, 0xebfec81d36aa1d8d
        .quad   0x66cf9968bb5edf4e, 0x510bea6ffba5f87a, 0x94d2a158600bd587
        .quad   0xa4f422e6aefb31b9, 0x314fae9818b5f4d9, 0x0000000000000022
        .quad   0x013e9c8129cd602f, 0xd956e5d748eaa8b7, 0xfb7cddbaf137ec51
        .quad   0x8034f1561ccf8bec, 0xf6ca8b997633d6c8, 0x3eca5d916c626c7c
        .quad   0x9a9a038902b60e4b, 0x8bfff0f31af6f5a6, 0x00000000000001b6
        .quad   0x27df0e6940b214cd, 0xf75e53c844a2229f, 0xeace85cfae56a403
        .quad   0x356043b5ded10c06, 0x1ff5b7e1f3f2f3b6, 0xc5821b86713250a1
        .quad   0x106d7f749cd9298b, 0x69041371743c283f, 0x000000000000017a
        .quad   0x78832cda15e70477, 0x3bf96937955427e4, 0x2a85f6e3e8fda9b4
        .quad   0x9b04c5ed8d7e9f63, 0xf078a4edc2b3125f, 0x904827303a3239f2
        .quad   0x4bf0f12ee60af07f, 0x9dbd28dcd7e98649, 0x0000000000000096
        .quad   0x46bfa7178ad59c7a, 0xaf3e937ec8ed4bb6, 0xa85a8d694fa95d2d
        .quad   0xfd271a2b71fe3770, 0x146c7bff257706d8, 0x5777302d63ff5aff
        .quad   0x8c04957f2abaaff6, 0x652cdfcdd15bfde0, 0x000000000000000b
        .quad   0xfa4e2a1adb0dd5e7, 0x23a2f8c132e17bab, 0x349a96ac9615abc9
        .quad   0xd52aa308f46629ec, 0xfcb31cc476926c72, 0x939239f40f4f1842
        .quad   0x09b1e9216b380bd1, 0xc8f53dfe3e1d7dd6, 0x00000000000000cb
        .quad   0x56173b84c356a3cc, 0x9a68d839f44e51f2, 0xdb0fda05ccc499bd
        .quad   0x10156880ec3ce4e2, 0xd758ddbdfdcd72b6, 0x0abade78cbc0a143
        .quad   0xde97f367b7f8183b, 0x3e7ab274d7d737db, 0x000000000000001e
        .quad   0x398c7bbeeaad98d0, 0x2e816acd5d17b9c5, 0xa0843ce55acaa5c8
        .quad   0xd3173617ec2aff80, 0x931a188e9875cc56, 0x48574fe82fa9e61a
        .quad   0xf456064c78fd70a3, 0x42f10ba3def5f48b, 0x00000000000001d3
        .quad   0x959235be7d5d5d46, 0x2447099ba68bdab0, 0x6dc51710a0be648d
        .quad   0xc972d84a83d10b49, 0xe7e452dcc10c1d46, 0x04b61316fa99c901
        .quad   0xa97a8c11a092ac1e, 0x07fcb9d0c341f42b, 0x00000000000000a6
        .quad   0x4a38c8e7142f0786, 0x79f19420b220925e, 0xf6a1cb1f2dd7ec15
        .quad   0xfcc9a940c08ee90f, 0x41c483a2cdd36541, 0x7e7cc2f7300b41c3
        .quad   0x0288f4e3a0f6521c, 0x155b43927dc3f7cd, 0x000000000000015b
        .quad   0xc37afc7a241b1203, 0xabe6bd4c9796cb3d, 0xadf2701c39d00330
        .quad   0x7e5a40c1c0d80946, 0xfcf9c2a68f353d60, 0xa28f7d780b5b3bfb
        .quad   0xe619bbe8136547bf, 0x47ca4a38c9504fff, 0x00000000000000a2
        .quad   0x8356165e06064c4f, 0x63b0e896894d08cc, 0xf9bfa3483b6ab029
        .quad   0x0e695d2baf1d11b4, 0x4bebdbaba8100957, 0xfe1b1f1f87382b37
        .quad   0x0de71719b5846aa5, 0xa42e94cdeedd33c3, 0x00000000000000d8
        .quad   0x16451ee077e5091c, 0x9c6987efa9e9be7a, 0x82c85210e4d0f7f8
        .quad   0x2b2d8612f21762af, 0xf20c6a4b344415e2, 0x50248ac79857a65a
        .quad   0x47e866128db5ce66, 0x0d88ea938a7cb1ff, 0x0000000000000193
        .quad   0x2cc0b0620250accd, 0xec7207a078aae3d8, 0xfbeba696fa035305
        .quad   0xa47c1d2f66a87389, 0xd5fbb9bba6367a5c, 0x949f1e20bf1c9580
        .quad   0x8c36dd4eac69805d, 0x8aecc529abd47d75, 0x0000000000000082
        .quad   0xd362531d01830099, 0xfc2507b843593d50, 0xe6cc104b93ad7087
        .quad   0x7c5ea5a92d804343, 0x0921db96b458dd56, 0x5257a40b3fede92c
        .quad   0x5dc39a6e5e63bb87, 0xc2bdbb8f1906ff24, 0x0000000000000086
        .quad   0x70ff45455a49182a, 0x2129255507faa828, 0xb477bbca8a324293
        .quad   0x8f48b3eb1066184c, 0x9299dbb9140d81ba, 0x2df2e1868e402f0f
        .quad   0x5882f0bdf921db8f, 0xfc0d8591bf1d43b9, 0x0000000000000116
        .quad   0x128d2627977bd199, 0x688be28686b3200a, 0xfc166636f830d5b2
        .quad   0x4dca47396f79fd92, 0x4c441dfcf62f8b4f, 0x1bea6bdc30774ed8
        .quad   0xcf612583f6823ac8, 0x366ec6be9f943c70, 0x0000000000000164
        .quad   0x9789f744eb019066, 0x82960b85d669460c, 0x1fc85cc5ca943286
        .quad   0xc833273eb41eb176, 0xf2b50a0fe9ffb28b, 0xc6bf93ee83b2b7c8
        .quad   0x24f5fd2002ae576f, 0x41da489b824cb915, 0x00000000000001f1
        .quad   0x03a233baddf603d2, 0x80e1c9f4db4936cd, 0xc6b117173b638b10
        .quad   0xa218153ce9a53b60, 0xb486e82aa267f1fa, 0xb4212f53eace6b28
        .quad   0x8c6df4757858cf07, 0xd46a1f31f767bb1b, 0x00000000000001fb
        .quad   0x2516ec824752bd21, 0x98e96b09e9deed77, 0x029bea4d730f9c8b
        .quad   0xa53469024d46aafd, 0x6fce4432b23e6a5d, 0x63cb6296c88b2e56
        .quad   0x7eedd5d6330c5098, 0xf11332cf07b73197, 0x00000000000001b3
        .quad   0x2f24c4a049933904, 0x049f49e4153941da, 0x619511159cc006d8
        .quad   0x4a220b9fa93189f1, 0x09ba0d6e4939b29b, 0x68c596848159f86e
        .quad   0xfe940453ca93fec1, 0xcf54c337c985fffd, 0x00000000000000b4
        .quad   0x2fae280c49f5329a, 0xd098e22c313d668b, 0xecb6d5b6bdcf0831
        .quad   0xc02327c6057acfe5, 0xc2afcc55e50a811b, 0x7162698384737f41
        .quad   0x5ed08c93cd311dc4, 0x77e778cb4377d721, 0x00000000000001ad
        .quad   0xfb7b609d3c75db79, 0x6fc189304c0a864e, 0x498012217d4c1bef
        .quad   0xe9d9e7c51e97bdd4, 0x80cdc5ad16ffb1e3, 0xe5c72b55df120eed
        .quad   0x827bd344dd3cf3d0, 0x36b3d96ff1aca01d, 0x00000000000001a0
        .quad   0xefe287f490c39530, 0xb4949fe02bebb88e, 0x7150b791e8637a15
        .quad   0x7ac8157bdb2c01e3, 0x6291c0333cdc0b02, 0x5d001435702c28b6
        .quad   0xb37d059417edfba1, 0xc272455374b01545, 0x000000000000000b
        .quad   0x93302fc35ffd9582, 0x1fa61e4eefdf4d6e, 0xd520b1a5091ead95
        .quad   0x30d9177b7ef98b9b, 0xb2bd300f16fecf15, 0xa546b9ee3d629b97
        .quad   0x2ee298787e77a943, 0xf82032875117bbe8, 0x0000000000000095
        .quad   0x9466770500bd4963, 0xbd7328a7e09bde60, 0xa748e632ca424bc3
        .quad   0x53fdd3b6989ea27f, 0x6646854573bfb168, 0x320a5b3e72a3389f
        .quad   0x2804ea266669ea98, 0xd0faff53b2499bc0, 0x00000000000001c3
        .quad   0xe0ae8d1504d837bf, 0xf8b8d6c2458c1676, 0xdb860af520253bdd
        .quad   0x017b8e9b4a07a28b, 0x7736dc92dba00c30, 0x83e23127637bd837
        .quad   0x2cb5b813a6ca8ab0, 0x65710458f2d3cc70, 0x00000000000001e8
        .quad   0xb339f067e1b8ea49, 0x13004eb322e2e4ed, 0x1964485070082eda
        .quad   0x74fdc8af31e43e58, 0xaacce61b4efbedb5, 0x3146b82fa09e3d3c
        .quad   0xc3c81df961dd8d93, 0x4bf239f7064890ed, 0x000000000000012d
        .quad   0x361fa993ec239116, 0x748cc7b8e8c10ebc, 0x3b27a935a5df3b9f
        .quad   0xef513a6b14bde600, 0xf1591dfb7472bcb8, 0x6cc0efc88b7e55c3
        .quad   0x48ffc024c73e46e4, 0x48e155ea977246a6, 0x000000000000006b
        .quad   0x7292cbd1c69fb590, 0xf701411b70a2313b, 0xd63488324e52bca3
        .quad   0x5343d978773666c4, 0xe119b5d50dff586b, 0x88f57201cb61c772
        .quad   0x782395610e9ab3e2, 0xad612735fe199838, 0x0000000000000109
        .quad   0xad4885d548dfe78b, 0x7242de8fb2e434b0, 0x57f2bac52b5f647a
        .quad   0x3d2ba066e6910af3, 0xdd0621539d787a79, 0xe948b50c1c1f891a
        .quad   0x59b3ad20af4c73e8, 0x7b9b3ade9d7a0e42, 0x000000000000001e
        .quad   0xae7d2ab68279ca3d, 0xf5de4b43a1086352, 0x8781ec29a8c009a1
        .quad   0x21f05880fee57c15, 0x07bbc49ecd2fe85a, 0x5613071f1d15cbf5
        .quad   0x745bee26af8e419d, 0x709535b48465041b, 0x0000000000000059
        .quad   0x9ceabc64ec8f0ef5, 0xab012d73a2460e31, 0x0004cd8dc0eeb96a
        .quad   0x60b4295071ec355d, 0x4a3e4ef557c4a793, 0xb24d7982dd6b4018
        .quad   0x963530f818dec0bc, 0x27b0c08cc73ab795, 0x000000000000010a
        .quad   0xc1dcbcc173a7355b, 0x96deac458177cfe1, 0x81e9284480dd0c30
        .quad   0x123c83b90c457ac4, 0xde1c5c55dd3f938e, 0x6fb564135700f531
        .quad   0x6e57680ab80e0a22, 0x51934f8e1836ec4f, 0x000000000000014f
        .quad   0x47efc20bc7ff222a, 0xac786b9583d776f3, 0x26a1cd373e4db0a0
        .quad   0x061348e62cf06492, 0x1ab92ebab4a1ead7, 0xba4b1686e590a0d4
        .quad   0x07c8d4c0c0e788df, 0xa4e5abbea1ec02ab, 0x000000000000013d
        .quad   0x052e8477e1209bf1, 0x638121e67e439deb, 0xbff7cb89fe6c3741
        .quad   0x5ae1e73d3f674924, 0x3cf2cf384a7e5809, 0x813a2f8bc07f2e8e
        .quad   0x437b2f6fe80e185a, 0x20dc5a41472a962e, 0x0000000000000152
        .quad   0x333c18143991b1de, 0x91f2cbbfc6e6d96d, 0xacf8f052741d14b0
        .quad   0x4ccd46681b9b21e2, 0x62c13e66801213df, 0x0720585b568e04c4
        .quad   0xbc2e8d5772ba7991, 0xc6b0a01fb2f0358f, 0x00000000000001e4
        .quad   0x9f46d67cdac97295, 0xce90a6b89f8d2e32, 0x39af6b214bb10f68
        .quad   0x0e8304471f044902, 0x66e3e19792170350, 0xc3f5f8b36214645a
        .quad   0x0308923578f782ed, 0xe6a3e1612b7bd64f, 0x000000000000019d
        .quad   0x121173be4cac0552, 0x2a12464c329ab4e9, 0xaf3d596e3db0e177
        .quad   0x1f521170427b0170, 0x55be9c9a225c04a1, 0x32be1fbab7b34518
        .quad   0x505ac58954c40bd6, 0x8fd9f53e80657334, 0x000000000000015f
        .quad   0x9305c8861462c977, 0x57c9f68c0c0a4ed3, 0x1e15e684eb72ff9e
        .quad   0xfa0b34f3fce10246, 0x932150e3f565640a, 0xc1488ff08202894a
        .quad   0x63cdc7e276d64d18, 0xd143c692c1a60aa9, 0x000000000000015c
        .quad   0xec6edf39a0e3a2bd, 0x9185655862c31470, 0x4c45f7a471d14eb1
        .quad   0xff8eb25465c65563, 0x32a811182ed674b5, 0x2abc727d13d07967
        .quad   0x385baaac8107e9f0, 0x0622ebec46c5d903, 0x0000000000000060
        .quad   0xd5daa56689f7fbae, 0x89a113239220b114, 0x31617be2e016c358
        .quad   0x74737a78af2aeff5, 0xec166137ccb94852, 0xcf61b345fb1ad9a0
        .quad   0xd3cb08b0030b3e02, 0x271a15ed31f4f3b4, 0x0000000000000083
        .quad   0x90aaca805e705c22, 0x655c9c39ff5cf255, 0xfe8882d1eb4e4fd3
        .quad   0xcb5cf9e24c0b73b4, 0xf814da79c5f7ee76, 0x1fdfdd3aae65c88a
        .quad   0x8ac2ae2fb5dc2012, 0x0c25dffa8dc7a894, 0x0000000000000171
        .quad   0xccf176d03889e708, 0xcf974879a97105dd, 0x706b95b0e2267021
        .quad   0x037b165a1faa4da1, 0x5b711bac6a0e49dc, 0xe9e0ee3b1bb05ad5
        .quad   0x2fdea1b8f555356f, 0xd8988cce1be7919d, 0x00000000000000e7
        .quad   0x8b9356f25b74f639, 0xc63927ef3cc270b1, 0xf592a8b6770e37a2
        .quad   0x9db23cb999ba6a62, 0x2bc863ac08cd4fe9, 0x6df7e3dc901b23e2
        .quad   0x68c7683717931392, 0xb0294b0a27d74d4b, 0x0000000000000167
        .quad   0x035536323447871d, 0x6d9bdf7010837f02, 0x56314825d5b99a0f
        .quad   0x44f7d28df1108816, 0x72f75f70bd077e89, 0x3899d2310c78a12f
        .quad   0xdf551b0be88abbb7, 0x103b4481e63f80c6, 0x0000000000000118
        .quad   0x8ae073a773d2c069, 0xa51136919b9e7ad7, 0x0469894e9e562317
        .quad   0xcf1a10be634423d6, 0x5f3637a03cf0ac28, 0xd860a5c5c239b436
        .quad   0x6b8ca5c6b98ed5d6, 0x8267f38271fdc615, 0x0000000000000163
        .quad   0x488e784d29d1dbed, 0xeb3a148e8620d553, 0x15cd859a2889f940
        .quad   0x7b3e60bfefbd9a85, 0x447ae68582477fe8, 0x8899f053e6de5342
        .quad   0x569cc990d58fdb18, 0xdfe3878fc730e8d2, 0x0000000000000167
        .quad   0x51140a0b3bb89425, 0xcfbc3327654d7f59, 0x3b828d07b5351bf4
        .quad   0x5c478d68ca3a617a, 0x42a44149c9532781, 0xcbd9be13ce0bd8f1
        .quad   0xae8c33ad3beb060d, 0x95c24b51a3bea124, 0x00000000000001c8
        .quad   0x9d39b91e64b9d91a, 0x9ff15bd08e9ffddc, 0x6f0e003b4184b4a3
        .quad   0xc75d3a8cdf00b246, 0x549f633965a3bc10, 0xe878501c9457eb67
        .quad   0xfdb009a3b146f5e6, 0x1bcd0bc4a77f2ffc, 0x00000000000000c1
        .quad   0x11a8459778b295fc, 0xaffc2f5a0921fd76, 0x0a8e4b23acf9f5c6
        .quad   0xa7c825bbde737970, 0xab84199dd1047936, 0x5491304b630cb9a2
        .quad   0xbcfdd02651deb494, 0x498e36bea5889ae5, 0x0000000000000080
        .quad   0x921001744df3594a, 0xb8d4d495f97b9070, 0xc49319bf83eeb302
        .quad   0x6b0dc9f682ccb0e0, 0x4f8fef68d649f943, 0xc18fb2c0766ae3b6
        .quad   0x0b14956dbb3a22b4, 0x3d62dd85cb22a2fc, 0x0000000000000045
        .quad   0x2599e4629a425b36, 0xf6b2bb40a9aef181, 0x49064620b3653422
        .quad   0xcf4186f0a2eae59b, 0xfb3ada54a1719b41, 0xcf99e190aff92feb
        .quad   0x12ab5d53e5ae949a, 0x28ce8e3716bf96c1, 0x000000000000019f
        .quad   0xfa0257e3de464ae5, 0x18c7af792b0c7780, 0xf53ce236d4fec375
        .quad   0x997e47d0d8725a6e, 0x35216d0ae073fcd9, 0xeac1e5c7a6e7f184
        .quad   0x1322c34071d30f62, 0x0c39d8e273f2ee52, 0x00000000000000cc
        .quad   0xad70d254f601969e, 0xcb3835caedcb4191, 0x8bb1ca56fc840c4d
        .quad   0xa090fc03a8fdc51f, 0xe160bf25ca4d4fe2, 0x20a4ddd212140764
        .quad   0xb4cbc4180fe40270, 0x481d2b087f233b8f, 0x000000000000010b
        .quad   0x69d0f5a840cd5387, 0x158bc318555298a5, 0x846270f0318ed455
        .quad   0x4ea7213094c71efa, 0xfb7fd6a9b5acf51e, 0x071b2c50def1f973
        .quad   0x64275d743787c397, 0x1078bd2998133026, 0x000000000000000d
        .quad   0x868270b64f34e1fd, 0x395ff21383e0cf0d, 0x1856d4f31fb66a1d
        .quad   0xf5ab446db324c3dc, 0x6dfbf04074901ebe, 0x1293b92ae9cb684e
        .quad   0x079b0803d9f739b1, 0x39b38fdd21a0f3fb, 0x000000000000013b
        .quad   0x234eb6b5e3492431, 0xe97fe00c85bd0132, 0xf2496665a1c8a5c8
        .quad   0x531bdeeab9bc5455, 0x800dd7dab67e1662, 0x50005de3228a7b62
        .quad   0xd9f786ffe85c11e7, 0xf2ef8e4f791ef001, 0x0000000000000121
        .quad   0xc77281bcb5133045, 0xa48a88d4ffe2038f, 0x883cc882ca7b3f2e
        .quad   0xb3c41c54b1fd0f47, 0x749c7f98a40c887f, 0x30bb595d2d75fcd6
        .quad   0x92d83f1587bb2c72, 0x19cd2d0095fbb403, 0x0000000000000184
        .quad   0xdef6dd1d01470ddb, 0xdb528879e9070fdf, 0xaf3e33abce1b06b6
        .quad   0x423e31f2870d77f4, 0x84c930fd3acdeff7, 0xcf0e18acdc7aac30
        .quad   0xb3feafa0c8d03676, 0x47286d74c87d5efd, 0x0000000000000019
        .quad   0x5d6f912f11570054, 0x590bc676bbb3779b, 0x1ce81e1a5a72d54b
        .quad   0xebf5d170a306e9ba, 0x2101711b33703314, 0xa90e44e09cdbf778
        .quad   0xe994d537fafd5959, 0xebb29e71933fd7bf, 0x000000000000012d
        .quad   0x1b70f3a39231b6e3, 0x01dd0a73ccfaf967, 0x79d7c3fc337caf4f
        .quad   0x3513b01afac22561, 0x01068796b7f86574, 0x106a47481c0ec45e
        .quad   0x0e2c2fe2b6017667, 0x0431bafdf6e99550, 0x0000000000000093
        .quad   0x48f19e421ecf0e4c, 0x472d045747ec4e0e, 0x4b11ccc454f3fa23
        .quad   0xbcac15df2b7f16dd, 0x37f665e6480a43fd, 0xbdee1ab61a693a3d
        .quad   0xc84bc00cbbd62a2a, 0x2660e74fc936cf48, 0x0000000000000128
        .quad   0x957722d1d4661dff, 0x2eec08c240987c3f, 0x1f545e2c1324a001
        .quad   0xbbdef6969af529dc, 0x7b50e5a83f7df4cc, 0x32563ca8a6534bcf
        .quad   0xc8b072a31d03603c, 0xd4b03f81cc4f308f, 0x0000000000000026
        .quad   0xc5d0c148e7757171, 0x86ffa60a1f6fe31d, 0x9f34b11232c1b956
        .quad   0xd12791301f1c857d, 0x3a7de7978781d0bd, 0x5ea59ada781b96a8
        .quad   0x33f787b9f1e995d7, 0x1050dd26120ecde6, 0x00000000000000d7
        .quad   0x3f5317dd00fff295, 0x4a3e63ef1c011007, 0x21db956eb083f895
        .quad   0xe9aec2d06909df94, 0x996436321f3b2e68, 0xe131f62aa152c53f
        .quad   0xc81a07317ec10522, 0xec924e2baed6951b, 0x0000000000000153
        .quad   0xb3e2f2eda49f29ad, 0x7159db52549a9d7c, 0x89edb8ad4e8e8c13
        .quad   0x7893cdf488f90470, 0x8c80686991b3e0e0, 0x6d80253369c8e8ea
        .quad   0xe6bd8906375dc135, 0x4bdff2fb8a9396f4, 0x000000000000019d
        .quad   0x07b2a355359191e9, 0x9f2c9bb4ec9208da, 0x7f0d79b8ede9e135
        .quad   0xf863ad1fcf7aafcf, 0x21a0be3a708d14c7, 0x132f85b716d2a380
        .quad   0xea5d9006ec07873a, 0x432d496ec7a49b3d, 0x000000000000002b
        .quad   0x7dd0d141062b6553, 0xb67d7308991d0900, 0x09bcedd3b34bda78
        .quad   0x00c166dc68df35a7, 0xa7ea08573c62f44c, 0x19127b4964a63434
        .quad   0x19f98439576ea83e, 0x80004dbb99d105bd, 0x00000000000000c7
        .quad   0x453aaede93260d19, 0xc0f27ecfa01191ac, 0x1aa4a29620d65335
        .quad   0xbbb8060364cafc19, 0x9a97cc85ad1fdb58, 0x78952d8987812b22
        .quad   0x6539a42ac355e1f2, 0x1f06274cf22f2ba0, 0x0000000000000181

// Block 1: 64 entries
        .quad   0x249f117475e36960, 0x3bb866a7ee9fd2ed, 0x3026e0e13eda34e8
        .quad   0x7fbb6c7e93970bf8, 0xfeb1c2bf27dcdc8d, 0xc733a64cdd3de808
        .quad   0x5f97ffc48bb6cd68, 0x2ec7949706fb2dac, 0x0000000000000128
        .quad   0xc2ae900d6deaf695, 0x5ee1de32e10054f8, 0xb5fdcf662c5b1814
        .quad   0x8ce075f063ccced2, 0xa497cec8a902acb3, 0x090f9094b49e1017
        .quad   0xe12e0ce9db15979b, 0x68b63a5172882d2c, 0x0000000000000109
        .quad   0x74e999a90b8e6bc3, 0xb1ddfc2673b0c226, 0xbcdb0bbd494d81ba
        .quad   0x079a5aa76741b460, 0xea2bb1f61cfbb9be, 0x7d40c48a2ed75db4
        .quad   0x7387c1ef352dd7bd, 0x670fc77dd8aa42ef, 0x00000000000001ee
        .quad   0x06ba00ac9667bc33, 0x8277ba0b01064013, 0x0cf39a2055e9bc1e
        .quad   0x08759b237739e0b0, 0x8675ebc25f873f16, 0xe1db6ca283aa2f94
        .quad   0x7f90bef049252c43, 0x8b737eaf30aea430, 0x00000000000001b7
        .quad   0xae49913436742b18, 0xa72ad96686506540, 0x9309f875a428c98d
        .quad   0x6506f886a4a6c5c1, 0x2621f419a6b4e612, 0xf70dc9f231bb7563
        .quad   0xd989ec47cef2dc98, 0xd8223b6dea0a31f6, 0x0000000000000174
        .quad   0xe60b0ac7037ce2f5, 0x4c033bd54340f66a, 0xa862571de174850f
        .quad   0x345bac41b927b293, 0x0de0bce7f02fc29a, 0xe4a3a167b474695b
        .quad   0x462245fa097c6040, 0xf7593cf2ca1d92a9, 0x0000000000000050
        .quad   0x1d55bf20e96ce28c, 0x316f4fe39243bf2c, 0x6b07ca5b65bf0a62
        .quad   0xb0609a167ffe4bc6, 0x411bea50b28fba56, 0x9e8adcf476f03495
        .quad   0xff1152fd9639996b, 0x4b74c347c681ed28, 0x00000000000001b2
        .quad   0xb83a9ec1148a97d6, 0x42558c48e1cc4432, 0xd72a6eaa9072d1fd
        .quad   0xb34e71f91daae9d6, 0x8c63c2e5aca34528, 0x6f5db7e7e89ae71d
        .quad   0xf3404a09a89a868c, 0x7204f53dddec04a7, 0x0000000000000134
        .quad   0xe78a2cca00e10a67, 0x494fe7fc837d65a0, 0x49d638883a70e6a2
        .quad   0x810ab02c1859f564, 0xbe4239e95957dff2, 0xa8d57405d00d6d76
        .quad   0x9c8662c71dd88d36, 0x202bd4bdcc3c1cc3, 0x00000000000001ba
        .quad   0x50b42bd75c99afd6, 0xac4cc1653f995674, 0x72ecdd215cdb1f9f
        .quad   0x9889c83c017ca369, 0xc13c01b5e802d5ef, 0x2ab33e519aa7c067
        .quad   0x022627e505befac7, 0x17eab72419f5bc7b, 0x00000000000000d2
        .quad   0xf304f11d8c335f3c, 0xda1ded9eb419b0fc, 0x94a052867f180ce5
        .quad   0x4f0a03ecc87d68ec, 0x2f4f8590e5562ac8, 0x3ed2b220307970e3
        .quad   0x20852a42b1dfa9c6, 0x724d363e5167b0cc, 0x000000000000000c
        .quad   0x34602c5fee145097, 0xd628531f692f560e, 0x428b64a23796cdba
        .quad   0x30707b405fa88874, 0xa990d7bf6a2560cb, 0xb6afff9e4dcade38
        .quad   0xe2c3e1233c67bada, 0x84cec58f8c07b376, 0x0000000000000044
        .quad   0x4e686baf46a9afa5, 0xb5be1f989486d2f7, 0x3eb967b5307a9ed5
        .quad   0x9628fa4de4adf490, 0x8fcf60becd06f056, 0x53392edd04c666cf
        .quad   0xb005e115232b587b, 0x96019eb869fef8aa, 0x00000000000000be
        .quad   0xb83ee6d489406f86, 0x86940230fe77a332, 0xa8fc9e48ab60330d
        .quad   0xa5137585c7f4f906, 0xf75f02b10cc6994f, 0x96cfdc38acbac8bd
        .quad   0x6f054f4b2bf080e1, 0x2a27c415577107d4, 0x00000000000000b4
        .quad   0x61be4158e30de75c, 0xd49e3523b467db51, 0x1f4052b95139eeb8
        .quad   0x8211bc46a5ee9e33, 0xe2d4baca37c02de7, 0x0f7093ce87a3e3f2
        .quad   0x651859905aa26fd0, 0x20cea9e5b2a8e9b6, 0x0000000000000189
        .quad   0x8f9a4d47a96a82ae, 0x05aab4c3c74a354c, 0x19267e1c5fed4218
        .quad   0xce8bf86b039086e7, 0x338d0fe0585bd863, 0x89e7290ac482f0e4
        .quad   0x48893edf6d0d4aa5, 0xd2601a7a6e24f3f3, 0x00000000000000a4
        .quad   0x5c5d1b1aa67f1a6d, 0xa7cb5d1d7bc0c3bb, 0x9632a2aef42efe3c
        .quad   0x223e0c71d3ac3f62, 0x7099ce942365ab9e, 0xed29033766c65c67
        .quad   0x378377211af67df5, 0x84f8cdcfc8839f86, 0x0000000000000014
        .quad   0x549c69380cde1ac0, 0xde0f29efbe31d978, 0x48906fe6075ffdae
        .quad   0x8324f98ee529f975, 0x0b984aa023c04fd5, 0x10fd628301bf6610
        .quad   0xb8aa7ac7a365035f, 0x994fed0a9ab45259, 0x00000000000000fa
        .quad   0x11ad66966282aa45, 0x378731418c8e2240, 0x0431befe0995fd88
        .quad   0xe8abfca2f7d7d0de, 0x59d56b0ad0da27a3, 0xbd3304960c33c8e9
        .quad   0x5805469ba2a629b0, 0xabf46ab14471c641, 0x00000000000000ed
        .quad   0x25ab5aa2f20f5f0b, 0x126e42292646a2eb, 0xdd0bd947d396f91f
        .quad   0x8534a781e1772fc9, 0xa42f2e798e4d08a8, 0x46b200d10a3ef861
        .quad   0x70f26c3d5f71035c, 0x25bb8b82d68440f3, 0x00000000000000a4
        .quad   0x98e9a72fd05c8deb, 0x1ab71dd9dae947a2, 0x432ebc9ceb3ed59c
        .quad   0x722a151b771d57ef, 0xb2e96a9da66f6791, 0x0fb76ac3cdba28b5
        .quad   0x44efa6b7e736f4b5, 0x4dccac8363970cf3, 0x00000000000001b1
        .quad   0x2b83dde18c938c12, 0xf858fb7d748e1c28, 0xb09e37e1babc63a2
        .quad   0x886d13cdca7d95bb, 0xa773ee617307b77c, 0xcab60d6f97b597b1
        .quad   0x94bceae41218fdb0, 0x46c6b1ff0ed43751, 0x000000000000008c
        .quad   0x95c9c3c7dba57fce, 0x8e260ec99f624a40, 0xfc094401c6bef063
        .quad   0x9f7e75bfc96c36da, 0xbcbc0d480b35bed6, 0x3b0eafc5783461b2
        .quad   0x693e70fcbb590a64, 0xef54b6c5db0ace2b, 0x00000000000000e9
        .quad   0xf88d783ed309824a, 0x6d4263330e2e1e11, 0xdb45109ef539b18b
        .quad   0x75228ea5e6406d03, 0x9ea1845583c2dcff, 0x166398be6fada80e
        .quad   0xd6aa181dd5427b5a, 0x18803176671aa2a1, 0x000000000000018d
        .quad   0xefeb0c093d87955a, 0x7c1669b9120293b0, 0x28ec3dd608943df1
        .quad   0x6f476a766d734da7, 0x0ef8a30d52803c20, 0xbb8b47d26de98ef9
        .quad   0x5fc8e891ea6b4017, 0x18d283d4a4164b65, 0x00000000000001b4
        .quad   0x799ff287b19ea385, 0xdad9465ee2847a8c, 0xf83984f77b5be78b
        .quad   0x9bd60c3b468f25df, 0xad5dcb512535fb1f, 0xebca021ed631b142
        .quad   0x66756616e79c44d1, 0x4575856adb511823, 0x000000000000010b
        .quad   0x52a8dcccb34302f3, 0xa262e7680155e2c0, 0x980a92c6aee085c3
        .quad   0xee59413dc024c027, 0x5fbb719edfae2d0d, 0xccce589ed7ec86bb
        .quad   0x279198dbdeec1c39, 0x06d880f60da5bb68, 0x000000000000007a
        .quad   0x5430b2f7410f1350, 0xa1240dd44d5d8250, 0x3c9b6d6f7df9d1bd
        .quad   0x4106d285a134a927, 0xedf73064fccc7c4a, 0xf4dbe223b54d8e5f
        .quad   0x4258c91f70d43077, 0xf69421004b69a754, 0x000000000000006b
        .quad   0xa6a24d40aadaa860, 0x97d97d2c1c1334b7, 0x88649468c5caa668
        .quad   0x022f64923488fd64, 0xbd8fe402e272e45d, 0x1b1a0a4aaadb1445
        .quad   0x6a026ae6df20f426, 0xc855cf17b256859e, 0x00000000000001c0
        .quad   0x89b6d1f8f6fd9e64, 0x252159c4411f9002, 0x9550d6e8c9b7d19a
        .quad   0x24d0ca243762652d, 0xb13e076d8c78a11e, 0x12a7332b7e6545b0
        .quad   0xc4532b3046baf207, 0x70063a1119b822a6, 0x00000000000000cd
        .quad   0x203c7b443535646a, 0xfd77898f12157519, 0x8fbeff0cccfe74a3
        .quad   0x8cef058b21235919, 0x701df47c81b66441, 0x2f6795dad8b23890
        .quad   0x565672cf34a2b012, 0x4f9afcc0c1cd322a, 0x00000000000001c9
        .quad   0xed40b5fbaf8b25ad, 0x9709c95af8c1b44b, 0xb66b006f0b457c2a
        .quad   0x07928cac4d86a447, 0x9f25682e89254eb6, 0x00c8e0b7f8c992f0
        .quad   0x28eb23f0d9e72446, 0x81b39dc9a2fa087a, 0x0000000000000196
        .quad   0x1bff67206ad29dd9, 0xd8f5c8cda974d215, 0x93e84116ee98011b
        .quad   0x487a0923ebd495c7, 0x12ba74d9103301c9, 0xfb2ab9d0c518bc8a
        .quad   0xbb34a932bb28e8fa, 0x36d5287210ca4308, 0x0000000000000141
        .quad   0x7052dfe1d2ac8dea, 0x6ddb6caa3a19c967, 0x8a6da010f7408424
        .quad   0xaa8d133a503fc849, 0x938331611b1eb8ef, 0x9c1670834a110028
        .quad   0x67b0218e9af3b9b8, 0x35faf48753566593, 0x000000000000008e
        .quad   0xdbd28b0c09e5d4c9, 0xa528891dfa59885e, 0x2fe33652a01fd997
        .quad   0x97593f11c040cb1f, 0xe6c4a13073035389, 0xcd76cd0295431d4c
        .quad   0x3ebaeb8cc66df359, 0xcdc8de5ddd8b5b9a, 0x0000000000000097
        .quad   0x9e4a0cbd46e5a43f, 0xabbad785f2d1489a, 0x25feb96367c507bf
        .quad   0x2f43e9fadd0f43ca, 0x26f6a1186ad83097, 0x60b9c8d35d0a1b81
        .quad   0x925d7477717fd2b0, 0xe7898e3be199b78b, 0x00000000000000d5
        .quad   0xbc4f1ea12b3d2349, 0xa45ff42f38b7963d, 0x2db02bca38ae8c2d
        .quad   0x175b8f5da2838f31, 0x0b5a4c06abec30c4, 0x0e3b7fa8b4b2381e
        .quad   0xf23c4ead7cfb26ed, 0x0895a4051adc8d7c, 0x0000000000000168
        .quad   0x3c9d1b57ffbc49d7, 0x4af2919788e2c4c1, 0x0bac62061e1e47e9
        .quad   0x2690cab97e71ee0f, 0x279ea3baea1ad010, 0xd0c07ed575ebdede
        .quad   0xa4be6081eaa4eb93, 0x23654be84506eff6, 0x0000000000000140
        .quad   0x9fb8e9b3f10bbdfa, 0x34da5859a360fa42, 0x51c0120d929adcd7
        .quad   0x7cf88adb18cd623a, 0x4eaa93ecd4a9ea82, 0xa017065f64c3de0c
        .quad   0x0ecba0d60efa10b0, 0xac481699a0ad4e7e, 0x00000000000001c8
        .quad   0x3aeb78a8f0cec4af, 0x16a3c66fc726945f, 0x3f184900e4c898a7
        .quad   0x17f0e3c62cc1c27b, 0x1c924ccc940e696b, 0x9a3202c89e15f65b
        .quad   0xeb722970aa157e23, 0x6a6db99e60be1367, 0x000000000000012a
        .quad   0x78f280d127febd42, 0x4ddeb58d2365c78a, 0x39f690a122f71731
        .quad   0xa140d609a5777833, 0x41da70f8b953f646, 0x9c43f3abdcb05335
        .quad   0x299b04df459da83e, 0xc517ef38a0df50da, 0x000000000000008f
        .quad   0x80400ca10253b5d7, 0xd29b9c8f78903fdc, 0xb91d5daa7c5b4471
        .quad   0xee9e8b2eafad459c, 0x26470dc166f1ed31, 0xcb8551dd9355cb2e
        .quad   0x462f0c38faf5ab12, 0xddb96ac96b386e3a, 0x000000000000002b
        .quad   0xf27394a8952ecf09, 0xe7ce2005b166a092, 0x37c0d7a52c28462c
        .quad   0xc0893a34554176e1, 0x3d2dd8ab307d28be, 0x06fbe45a0a596e0a
        .quad   0xa98640bf12370ff3, 0xb1b28f62ee0169c7, 0x0000000000000129
        .quad   0x86c3190dc8e459c9, 0xee1826d696802057, 0x5dcf882a8b5d1d0d
        .quad   0x866595b41909c6cf, 0x283177b988d71045, 0xd70bba0ae60ed5c6
        .quad   0x8b3075e3f9d3ebe3, 0xc04263bb1fdd7dd9, 0x0000000000000102
        .quad   0xa773d89404570895, 0x05d75462b92f7c0a, 0x2bedae81e70f9c6d
        .quad   0x873a58236cd75d4a, 0xb86e09ff4f1295c8, 0xf51212c647f74552
        .quad   0xa58362a208862f3a, 0x7a6c3eb916b67e2b, 0x00000000000001d8
        .quad   0x4fcbef31bf3d303d, 0xefe0bdf60f2f401b, 0xe52c11c9db6ad4f3
        .quad   0xceb5255fcfa9563b, 0x7be5eb4a9a348278, 0xcbf198a0b642bbc1
        .quad   0x2a6b510bfa1482b6, 0xf52f395323dabde0, 0x00000000000000b6
        .quad   0xd5f372c07734b2b3, 0xa03417f803f35887, 0x14af68bc045769d2
        .quad   0x43751567df8a30b7, 0x3aab87a9020a7070, 0xf4bb11f751477e1c
        .quad   0xc3d48c7030948286, 0x84cd28b77b3fa926, 0x00000000000000d6
        .quad   0x3dd403b7d66f4521, 0x0a2d0a2dd271dd82, 0x5c8a3d99f7abd109
        .quad   0x2c499a39349f0906, 0x8e2fae1c62a03cea, 0xb099ae825efa082b
        .quad   0x14ab7b13e8ec1b0e, 0x7d893f314ef986a9, 0x0000000000000152
        .quad   0x911ad67fa18ab106, 0x1b4f1abf93e9fb50, 0x89318081629e1e1d
        .quad   0x88ad524f7e7cc6c5, 0xece3c8bde7c2f6d1, 0xdbfeb56e437ed9c0
        .quad   0x24408dacd7f4cfa1, 0x4c800b4a2001931c, 0x0000000000000180
        .quad   0x7d3336e8b72aa40b, 0xfa438431d0b9e7e1, 0xa3b93c6d7d74ab49
        .quad   0xa0ac99322e0ae837, 0x9f6bdc178c24f2f0, 0x549a091e738823d5
        .quad   0xcbe687efa3bd8beb, 0x421c50d9431ae3f7, 0x0000000000000069
        .quad   0x95f8dcd926599e0b, 0x53430e1e7da8a846, 0x9576c9f6a8e543f4
        .quad   0xff72c79d8893b8ea, 0x203cda23667f1ceb, 0x9646bb38b9f1a85e
        .quad   0x54eea44f2ba7e1a3, 0x690c8712f02eac6b, 0x0000000000000077
        .quad   0x8baa47531257038e, 0x60910419c133c7a8, 0x347a413def233dfc
        .quad   0x080427ad8c09a972, 0x74a4c2ea21db082a, 0x17f3e40b0593071a
        .quad   0xa0dcef6ee6651300, 0xf042f9894500b449, 0x0000000000000015
        .quad   0xc172d37a89520779, 0x1f9aba5028ad8ad7, 0x4e99ab944348fd1d
        .quad   0xf333d1796eaee219, 0xa39bd6cf0f4705ba, 0x1c2fa13c9e8efba3
        .quad   0xc713edca94ce2891, 0x95e3a64ded655a3a, 0x00000000000001e9
        .quad   0xfc85062a351ab9ab, 0x1d9d3ee3c6cceced, 0xf123fba671574f7d
        .quad   0x6835e09f94278226, 0x851beb3d17f199cb, 0xa7b73412ef1b7895
        .quad   0x757c4a5adc5c0348, 0x7bc10fe8da96ede4, 0x00000000000001f0
        .quad   0x730e3381d52352c6, 0xf6f3474dc5dc03df, 0xa93389db2307ca26
        .quad   0x0a0ee20c9219bbca, 0x70bc509590eaf42a, 0xc7da1b76c6cf15e2
        .quad   0x79b73887266287f2, 0x100548d2b9eb1de4, 0x000000000000008e
        .quad   0x6653d69c898db97c, 0x4c03708124505c5f, 0xc96f2eccde7ca880
        .quad   0x67c6fd95ff670b6c, 0xe231b0ad00a875a6, 0xc83ee1341b31ae2e
        .quad   0x3d2ec647282baeae, 0xee53192bd97b523e, 0x0000000000000028
        .quad   0xca286616295e5f88, 0x1838a2f404cfbe4a, 0xd8eef5ef2349cf44
        .quad   0x2813b08222b41a1b, 0xeb322df906d1a6d5, 0xf12b7d65fc7f0515
        .quad   0x216f2a2f71a3ca26, 0x40aa62b1abb1d8ec, 0x00000000000001c9
        .quad   0x2c17d19d1b319041, 0x85e924bd9c6f3d94, 0x40e0c432030e04ea
        .quad   0x032900a473055b21, 0x0fafbb6cd7954759, 0x2167036c70637b73
        .quad   0x4dfdf61c59426de0, 0xf4e2aa16eb879092, 0x00000000000001b0
        .quad   0xe36aaed19c4dc3ac, 0x1650643738bcfcf3, 0xa6c8bbfe089a6df7
        .quad   0x1b73bb13782c3449, 0x8b774d3a79c9e505, 0x104da340b7fc82c6
        .quad   0xf920dbed13589937, 0xcbf3a1a0268bfbe2, 0x000000000000003c
        .quad   0xe695d30794458464, 0x60de8046612e178c, 0x98a3be3c5ad6ca2d
        .quad   0x87bb315160bf1c2f, 0xd480cec1a5db7653, 0xae4075a8cb33795c
        .quad   0xcf844adaeffb7a56, 0xdc14894ec8b49e6d, 0x0000000000000135
        .quad   0x3b862969221fa91b, 0x7c88daca6502a4ce, 0x2476de002610ec21
        .quad   0x91bf4449fb2ba3a7, 0x816fa8e0974b9ee2, 0x46ca3dae98f551f2
        .quad   0xa64546ea217c25b8, 0x64b131789813f307, 0x0000000000000095
        .quad   0x7968bb0a3b737c38, 0xd483ccda56e38e3a, 0x0e5aa01f5cf5c72b
        .quad   0x8825fa4844c9d08f, 0x3bf8b57011f209c5, 0xeb6fcae70bc1032a
        .quad   0x54b904c056ee08c4, 0x8edc291cc9c36da2, 0x000000000000005d
        .quad   0x9622c0093edb2ac2, 0x87ed001df297054f, 0xa80ef4c51b036439
        .quad   0x29db2574b050e377, 0x6e94a717676632dd, 0x5d5d3a78c8ff52de
        .quad   0x8e7e42d595cfbd67, 0xc6aee46fda4c0120, 0x0000000000000025
        .quad   0x9b27e37d8eb430ee, 0x4e78dc15bd3b4f0f, 0x10b7cfc8bfae23bf
        .quad   0x550134d073d5f935, 0x83ba90e3fdf7b43e, 0x92de530eef84f7c8
        .quad   0x17771ac7ceedf247, 0x49a93882b7f1fa90, 0x00000000000001ef
        .quad   0x277b20673e24c8ff, 0x9b167a59b5490a05, 0xbf413093524f04da
        .quad   0x2e4e4689630c8ee4, 0x331858b9b22fffe9, 0x33d75c99a6b9245a
        .quad   0xa78a7c6986929866, 0x33715043a2b904c2, 0x0000000000000113
        .quad   0x2bfb5f9715ec5cbf, 0x087241daaf46b84f, 0xf5fc4a2658d8cdb5
        .quad   0x963c0da5d3dab29a, 0xe0c82ab48d54615a, 0x58aa23e9d3aa5e07
        .quad   0x06cc380156627ff9, 0x383f19ab909b0655, 0x0000000000000135
        .quad   0xdf67d39de37d52db, 0x528f2f73fc32eb48, 0x25fac22c6a6835bf
        .quad   0xb34fd664c99d782d, 0x767136d6695e3a1f, 0x30f01eb9b84e5a34
        .quad   0x5538f0970f58ac08, 0x389ad9fc0e654c60, 0x000000000000009f
        .quad   0xce1d75b5e3de1c4a, 0x4c18b3b3ba51372b, 0x3abf21301d24ee92
        .quad   0xbb98127baa9c30ae, 0xf8d460431a937857, 0xc4b81c73c8e5391a
        .quad   0xbaafaca522cd9d1c, 0x46dcc13a10884346, 0x00000000000000eb
        .quad   0x18d49b480ae039bf, 0x41dab7a2a0bd77a9, 0xa5f8a4ec24caaf43
        .quad   0x8a0de70a69a96ca6, 0x4e0168f9db1410ef, 0xfb02b5595463fd0b
        .quad   0x8f196358c072edff, 0x4450ae48bd243c87, 0x00000000000001b5
        .quad   0x67b7b533bc14f52a, 0x0073b6712c866c89, 0x60aaaad8b6073ba5
        .quad   0x57d8e2933f92baec, 0x7fca85a333edd770, 0x50816b20c87d5aac
        .quad   0x1a599c2b9d177a96, 0x3f1589a8b490cda6, 0x00000000000000a9
        .quad   0x92623fee53010b7f, 0xd93c9a123d2659b5, 0x9e93b9c423353fb8
        .quad   0x1d2cdbc989917a6a, 0x3a8e0aa8c30e2258, 0x6330b83f7152f9ce
        .quad   0x3355372ff4d8922f, 0x90deaf44fac5bc3a, 0x00000000000000b4
        .quad   0xd0ff3ae390da05fa, 0x0bd02c156a7f66e9, 0x2b151bb0a5e7ac4f
        .quad   0x8d80373433077f2f, 0x7dcd76a8a0167b79, 0xca46375e40276b33
        .quad   0x1b3664efe2479e4a, 0xfa1a3bd6e7ac9f83, 0x0000000000000005
        .quad   0xb22e14fed24262d4, 0x57ad3c013d45c3ba, 0xdd20376a787858e3
        .quad   0xbeef7a2a688eaad3, 0x9fe967a0d671a908, 0x3835f5b40d128ac4
        .quad   0xeb5cd85151baba32, 0x02ffac3cc59a47da, 0x0000000000000058
        .quad   0x3754ce89eb5ea83f, 0x4480c8edde4378b4, 0xdd4c30a1b0243198
        .quad   0x64960b333821ef3d, 0x0b4488068696d285, 0xf8844ae0336b6c3b
        .quad   0x2703b33732aa11e2, 0x00f37d1bb8506505, 0x0000000000000079
        .quad   0xd596da7c79f7e8d9, 0xaaaaae531f3c9254, 0x0a9e37fdcdf715b7
        .quad   0xf70db961b9ef8637, 0x5a11bc992dc01888, 0x380b35ae94341b4b
        .quad   0xfa0d47a00c89eb09, 0x9cefb5788cc7f2f2, 0x000000000000013b
        .quad   0xab715099ea3a96f5, 0xc226f5a6932c48ab, 0x4b98c6adc927b7e3
        .quad   0xd5e86ce8d10db90b, 0x4de7237ae3494c4f, 0xb1eac12b045e4281
        .quad   0xa989f3ee5e539e9c, 0x7b8fc11a39e0fa9a, 0x000000000000019c
        .quad   0xcfa0e41fa2bdb150, 0x306b35de1cfc9971, 0x6595b596854965b5
        .quad   0x1cc8c46d46add964, 0x002e09432dd8a6e5, 0xb87b3eddd4f1dbc7
        .quad   0x55cbb8385675f95e, 0x9bf4d29d5f0118a1, 0x000000000000006f
        .quad   0x250036c0725521b9, 0x0dd99a4bb87b4ecc, 0x1022ec7e5b588c93
        .quad   0x90a9ab8123ee5f03, 0xd2026b00c64180aa, 0xb1e3481089fd2154
        .quad   0x949bbcd77767f25e, 0x5da01cb8c7c432c1, 0x000000000000011b
        .quad   0xcf2bf28495588086, 0xca79a213a5550ed9, 0x73eeb32518c88b4e
        .quad   0x918f86cd6330e3a5, 0x4ed86eaf2217bb7e, 0x0ac6e8346d9ef3e7
        .quad   0xdbbd09cda7bf60ad, 0x524739a81988cd13, 0x00000000000001a7
        .quad   0x71707a22f6db94cb, 0x85730f4449a95d96, 0xae2258df5798dabe
        .quad   0xf02387b1ff736b4e, 0xb11e124b67f3e3b4, 0x44157237e85b98ad
        .quad   0x3e69fc3beb9eb924, 0x7ffca4153063b510, 0x00000000000001e0
        .quad   0x89227cef20868389, 0x10ac342f07818179, 0xc908f22d5b9657d8
        .quad   0x9c9d4ca37383a9dd, 0x902be516d1ab2365, 0xd5415024c79f8ac0
        .quad   0x546babc8c06810c3, 0x2ae6d6e997fb7df1, 0x000000000000018d
        .quad   0x0c75d887a4c0449b, 0x6a36d9896b0795db, 0x6826720f8fdd74b6
        .quad   0x5f09aff6aa55b1f2, 0x5f55f60bd85ecdc5, 0xdb084cee8dc37c08
        .quad   0x1b2c2ece4d8c59f0, 0x5690a29a03b86df4, 0x00000000000000f7
        .quad   0x46396f5f35d6e4cd, 0xbb2ac7e0b2e11664, 0x3bc984e5353b62ca
        .quad   0xca340d2856b35c3d, 0x601f17fbc4995069, 0x3d33fd662204398d
        .quad   0x3880c377da1b4b7b, 0x6af27f7a644b11df, 0x0000000000000039
        .quad   0xb6152ad1a23aed06, 0xcb674b4f46c16d91, 0x304c47de26b66c7c
        .quad   0xee02ce118c30aeda, 0x8a9f670c565ccb42, 0x53628fd7f137f725
        .quad   0xb2e7ba39019eba0d, 0x948952c23e885dd2, 0x00000000000000a7
        .quad   0x5bc380dbdba3724a, 0xc31539d7063a0b05, 0xc3bc2750bd5b44d4
        .quad   0x15a2e1d2b9191557, 0xf19210a57ef43d5a, 0x8fcb0bf791683c95
        .quad   0xb754223e3b165da7, 0x2a825ccda1bcca2e, 0x0000000000000145
        .quad   0x93c4d3b6c8af8cad, 0xda7e61e0e18786c1, 0x88b5cc0897df7a92
        .quad   0x777a00cec9d5845b, 0x2fd5efa69ff6a4d9, 0x8dec5206ca9f6d90
        .quad   0x0c7794dd7250d2b5, 0x2ec6c509c1a55f95, 0x0000000000000094
        .quad   0x77bb14d6ca8f50cb, 0x8899d6ac557b30d9, 0x25209f6c82056899
        .quad   0x8c64dfb18f79661f, 0xd2a28fb5e0d0cbb3, 0xd8bcccb44918d886
        .quad   0x54409c645b5b15f7, 0xed4f0717ea632fa0, 0x00000000000000cf
        .quad   0xe72c78c389d277d5, 0x55421254d42f8136, 0x768cb0b8294c87a5
        .quad   0xdc6f7f8d79084ce3, 0x74b87fef6ab15be9, 0xa673d2efdc623dde
        .quad   0x1852c93a74ecfab7, 0x5cc932ad482d5edd, 0x00000000000001c1
        .quad   0xd4e90d1a28d169eb, 0x04b57b6f5bc72d29, 0x28f560a6176d942e
        .quad   0x2fbbbc097988ceb9, 0x966c6614fc74d63a, 0xffa53d5bd46d5cdc
        .quad   0xb04508a3263f878e, 0x6e13634ffbae115a, 0x000000000000016e
        .quad   0x583338d343ac7e92, 0xe206126a00118776, 0xc7a6ffe00eee6011
        .quad   0x97c9961f7c968aa8, 0xa3724067680c234a, 0x9bc76025102d511e
        .quad   0x6349809c6f035d5b, 0x3fc1db847be0e3dc, 0x00000000000000b7
        .quad   0xc406650e97fa9187, 0xebba73114f788379, 0x7306bc4c1577f8b9
        .quad   0x7a6bac6463a9a1ec, 0xa047277f8ad2f84c, 0xe446b4d9b5b7233d
        .quad   0x46df07dd03b094ec, 0x517a3d384fe60075, 0x000000000000007c
        .quad   0x8203d15f4051038e, 0xc5e69030045914a6, 0x2e901c79a0fa841c
        .quad   0x4585cd8a2dff4953, 0x2c3d265186cdd238, 0x0b536b1f3904553a
        .quad   0xb2b1f8bcb196bbe2, 0x38d21edbbd63b310, 0x0000000000000038
        .quad   0x39c7f20d377bffef, 0xbe220a747cc5917b, 0xa21c8b75fa22b3d1
        .quad   0x975701f167a7dc81, 0xc8daa9ae0e13959b, 0x8a467bd99d065882
        .quad   0xdb0ad1f36f349f4e, 0x55636acc4f676f58, 0x00000000000000c8
        .quad   0x2e8b0d4533361291, 0x592199e79a2270ab, 0x25298ff831ececa2
        .quad   0x52ab5854886645d2, 0xe3163d01a56a484b, 0x70a1c6be6eb40113
        .quad   0x0293e39cff4834be, 0x92eac0672282cdf6, 0x0000000000000038
        .quad   0x277287e6aa670f29, 0xa12ccdd88230a76c, 0xa242ad4f579af705
        .quad   0xa5795931ba2b33ee, 0x78a57a92187529da, 0x19d7f626000574d5
        .quad   0xd40d627217634a39, 0x19034228c499bbd9, 0x0000000000000092
        .quad   0xd8ab2ae3b0e2b97a, 0xbeee69313654c244, 0x0b462365562e8c4c
        .quad   0x13a015a668be5347, 0xc8d333597e6cbada, 0x9d9061173df909a1
        .quad   0x9b3bfe3feed40d56, 0x3a6756efc4a26d6c, 0x0000000000000000
        .quad   0x7941eaaf39dd5ad2, 0x4a25ade24aee0db8, 0x3c07890b5baae52f
        .quad   0x235f0caa02e2d71e, 0xbbc496b51df4ce44, 0xe9cc07348a7538a2
        .quad   0xd8c3e8c4a7b5cf57, 0x4f515990c7a67858, 0x00000000000000b1
        .quad   0x3276def4e880d74a, 0x73c1f20688c3750c, 0xebf64d5fd0263b70
        .quad   0x558141fbda78393c, 0xe915d47ffdcdda3c, 0xd295c78dfef5d623
        .quad   0x32137b99aa1d04f6, 0x6d37faa1b7df6b25, 0x0000000000000197
        .quad   0x576e954cccd6a135, 0xcd16b8328cf329e6, 0x79d3b0d30909f094
        .quad   0x6998ad25b5181fb2, 0x8e77981b5f76d0a7, 0xd971d91214f57cbf
        .quad   0xa7144c550d20bbf2, 0xc72b1ee5f195dbff, 0x000000000000006d
        .quad   0x92da8373ba272d43, 0x4e466e33eb7af79b, 0xec7e272c8bceabe8
        .quad   0x4fb26f4523c3e7f1, 0xf97837b880f14077, 0x2156e06ace57071e
        .quad   0x8f1e5152f3d7410e, 0xcff45b5e89ebb861, 0x00000000000001d6
        .quad   0xe821b91dacd73135, 0xba36ffa34270b605, 0xf88eea3ffda3516e
        .quad   0x9ad60e5df86d9620, 0x589697d0863f5134, 0x5db286bd53e66ab2
        .quad   0xcc6cf5acf8348055, 0xb747535670669e4a, 0x00000000000000ca
        .quad   0x514a982cf44716c1, 0x5bd25d2698295c4a, 0xe6ee4a884fdb8e0c
        .quad   0xd38a9d1febfe314f, 0xc6f4a1d7c9ddb124, 0xc8d0cb7f8be57099
        .quad   0x15585cef4f1fe8d6, 0xaf8ee7551b2bc0fc, 0x0000000000000039
        .quad   0x673bf67f61a74adc, 0xa3f5433ba262132d, 0xb2945b698c2d0af0
        .quad   0x5eaa5619f2d1401b, 0x1592e1d4b7df74f2, 0x52d8c5978ad1fa93
        .quad   0xf7d6567182f3a505, 0xfab5d44ad855f87e, 0x00000000000000d5
        .quad   0x7b8bd82b66eb6073, 0xbd4ab69d64417428, 0x68e698cfeddf7e81
        .quad   0x02bea7171cbf4c54, 0xd808fa9f529ffa46, 0x6943f3a1dc67f545
        .quad   0x2b71cac64ee4b29e, 0x70ad8d4b686d35e5, 0x00000000000000f1
        .quad   0x426e4f79d14c9ac0, 0x57f812bf4fde5c0a, 0xa75a757b974b1feb
        .quad   0x1094811b3c346774, 0x37b889dd829abac3, 0x565cea47c8b9666f
        .quad   0xb1b6e580e2833129, 0x4d46c4b7024a2b4d, 0x00000000000000a0
        .quad   0x7291f0f79e63e57a, 0x5bdcdd853ee6d176, 0xf1da085853a8cbca
        .quad   0x788586e9b054038d, 0xf460042c98e9f650, 0x88b244eccc0ac370
        .quad   0x0b170d48bc9ae016, 0xa2a6f5fd9d73b031, 0x0000000000000191
        .quad   0x5f5c6ea918140406, 0x7799213e74be4d36, 0xf69292cea552df76
        .quad   0x2320a05aa32e0421, 0x8328bf7d13935714, 0xf9f4270e9529a69a
        .quad   0x122a5910dda0f27d, 0x109e2ba843c15e83, 0x000000000000017f
        .quad   0xd5af2310bfaa51ed, 0x2b6ac9aed7df1e7a, 0x4c7afe594bc3535b
        .quad   0x40b1c2ec6769cbe5, 0x1dd1982075548042, 0x0f5817e9bb0ff60a
        .quad   0x44a161da68c84a2b, 0xfe161449446f2ef4, 0x0000000000000042
        .quad   0x0dddd6b19dd8e820, 0x192b1db2c21760ba, 0x1a5b89a71286cd32
        .quad   0xee2d06b9afe71b98, 0x5b20da776056aff6, 0xca77525bcff6f768
        .quad   0x706e986d667b5b10, 0xb0a9962c8824c471, 0x0000000000000015
        .quad   0x12aa1f052b3d686e, 0x6f3902361cb7ac04, 0xac3e4c7b2870a75d
        .quad   0x65c73c5367ef3d23, 0xc87e508d93a49437, 0x06a946c994951a39
        .quad   0x73ad055f73e3882e, 0x7a4ba5bfef086b8f, 0x000000000000017b
        .quad   0x2c2b13e5c9af6233, 0x5fe4b466a5555392, 0xa261b0ac0ed76297
        .quad   0x2b0ade24f1526309, 0xe0b2bbcfeeff291c, 0xff2565cb07158363
        .quad   0xe0b57afa768b93fc, 0x061debc2bc0b02bd, 0x00000000000001be
        .quad   0xad2bae61832ea3ef, 0x6679a03ed6b1af82, 0x99a7d0154d826a95
        .quad   0x2cb862394dd35d08, 0x0eb1e1842e4c2199, 0x4220d6763f061442
        .quad   0x846605c85cb73b1d, 0x278837c608a8b8a4, 0x00000000000000e2
        .quad   0x2d1e95d0c2d6b078, 0xec2ee3872e9abd26, 0x418e5dd191c1ce0e
        .quad   0xc5a04df19fac151a, 0xd959b6dcca89fb03, 0xa13fc70243a28de0
        .quad   0x6527e200dd99f6ee, 0x62f4c7f45af43adb, 0x00000000000000f6
        .quad   0xa8af2c23745de84f, 0x32423d7433488692, 0xa1cf2cbc2534bcc2
        .quad   0x005632e66e6664da, 0xd324556ef71174d2, 0x713e163840d55307
        .quad   0x87c45ac75affa6e6, 0xb8059c38c0ff03ed, 0x0000000000000062
        .quad   0x15f0b1c1a6a1b5cd, 0x78a0a34e50a9d717, 0xd8b523179332a343
        .quad   0xc495d8b44be533fd, 0x602f061e4aba96d4, 0x8b5fb798bf8aed84
        .quad   0x8ca2b2d82186f7bf, 0x0d9cd87a82156739, 0x00000000000000e8
        .quad   0xc8839b191cede608, 0x5cbdc0f9d34e0caa, 0x81f4bc7ae16a0d9a
        .quad   0x7f1484acedfe4a64, 0x8086c2492ad3dbc6, 0xc2d274d75a54d8e8
        .quad   0xcce9dd30f63b5253, 0x82a7d32eee1a9d2c, 0x0000000000000146
        .quad   0xc32b3ffc9d287a36, 0x39c13bd3158ef3e1, 0xbeb4f511bc466377
        .quad   0x46d0412565e81da7, 0xaaf2129b5e69f678, 0x2333b303d998197f
        .quad   0x5785b1adddda6bbb, 0xf0c90f3c4180c49a, 0x000000000000019a
        .quad   0x23370663d0e9cb8e, 0x884ec86a5a85cd38, 0xa9d6bbbff1d9250e
        .quad   0x59e0ec9ba14d29b6, 0xe3650efa9e073485, 0x505fe24589cefdec
        .quad   0x81d3a2622c86b319, 0xa80a025a198b3e49, 0x00000000000000ae
        .quad   0xd1fdb6c754ebff7a, 0x2690f947bb14cf55, 0x7fba054a92a1c203
        .quad   0xabec4ab8b20de2ca, 0x6876a277c9d7da9b, 0xfb7d531745ce1c54
        .quad   0x116c7e97df475279, 0xa689b21ef6a0554b, 0x000000000000010d
        .quad   0x5625529da3a33503, 0xca7f5745401b4bbc, 0x24ad98cf9eedae32
        .quad   0xe71c259da570e7e6, 0x76e7bda2ee993302, 0xfb14d401b81519a0
        .quad   0x46114478b03bf489, 0x3f43be34cd916e9b, 0x0000000000000177
        .quad   0x20a8f7e763b78c87, 0x657a7bfc42e03f67, 0x91b5b2687be96937
        .quad   0xd86a4fba015fa1d3, 0x9093bf238006b00a, 0x4c2b5ebbeb6fc8d1
        .quad   0x0c5565efb5023a18, 0xec4d8981ca55f5b0, 0x000000000000001f
        .quad   0x0caad3b14f47d45c, 0x74c550f7bcda457b, 0xdb7ae25373e3c1e6
        .quad   0x5adbca66bc977ce8, 0x16b60c50a24353be, 0xdc3be5aeaede3da6
        .quad   0xb0bcfb606b20b83f, 0x7709620d8cbd2196, 0x0000000000000038
        .quad   0x9e0e01030b79adda, 0x2feaccffc725bf90, 0xdbb2fc7b39e2dc24
        .quad   0x4bc09248155d97a4, 0xa0e59bbd8a1e64b7, 0x27871185e3bed14f
        .quad   0xc307fb9f0ada39ea, 0x6fc508f7f28009e8, 0x0000000000000183
        .quad   0xac7cd53f9285b22b, 0x98e66f856f058103, 0xe2a12561b12e26a3
        .quad   0x0079a22980adcf4a, 0x993c81e13526c29e, 0x5c8fee245bcce09c
        .quad   0xe2e169e1fd3c652d, 0x1a8be3a67ff16cb2, 0x000000000000000b
        .quad   0x4c51a16efb1f6e4b, 0x15be6142d8533f2e, 0x445dcc4d46bcacdf
        .quad   0x9f56d7e140c9d1aa, 0x6d29206d33eecf7f, 0x15db900f28cf69ce
        .quad   0x8d6ed27635486ec2, 0x947f5e182380ea97, 0x000000000000015f
        .quad   0x428c0f6127c0858a, 0x4173c978b9b0fcbc, 0x583ed1b0bd8d351f
        .quad   0x9dc320632d530988, 0xe2d1857af6178923, 0xcd8724ed77a29aeb
        .quad   0x3da551ca51fd7ea6, 0xe6434f11ddb377ae, 0x0000000000000104
        .quad   0x595f2de92d61dc03, 0x1a85e870a89e4b24, 0x19e8aa9f9e91c369
        .quad   0xb9e60eba7e054008, 0x9478238aecb1582c, 0x9c39d6838a3acbd6
        .quad   0x0fdff4ac268f94a2, 0x4e729bb6d3320836, 0x00000000000001cf
        .quad   0xaab725db7d330238, 0xa5638d3a1256eecb, 0x64a9b26c9df55d42
        .quad   0xb34f6e9803abadb5, 0x1d45833627a0f4b3, 0x3f9961438b875595
        .quad   0x4e56416f919c6cfa, 0x01b484b8dab038f6, 0x00000000000000db

// Block 0: 64 entries
        .quad   0x094f83b54d0a1821, 0x33f56055a07085c5, 0x5a26b2047a36f23f
        .quad   0x60ff4c151eb17053, 0x7633fd533e426841, 0xc96443a6bb566e60
        .quad   0xebbd3b3e60707703, 0x27916f79627ff4cd, 0x000000000000016d
        .quad   0x7592310cddbbf3f7, 0xcb732b26092a67e1, 0x8b18c0fb774b9076
        .quad   0x1a60ad2853b88ccd, 0xf7d9f68b69f514c6, 0xb03d93cb60a4cefa
        .quad   0x90d46c4875b44a5e, 0xabf3b185a6f15ef6, 0x00000000000001f5
        .quad   0xe17531703e0d3f54, 0x3e02dbdbb0c0a718, 0xee6814b555def5da
        .quad   0x4c0dace31b5759ec, 0x2bcde2754a71a1f8, 0xd85fb253a4f9f198
        .quad   0x657fb06c46949449, 0xce0652bf1208dfe5, 0x0000000000000099
        .quad   0xa52afb14fcf3b3a9, 0x8b30bf3167119a3e, 0xf1db3eb834c01250
        .quad   0xa96997f69d6f754a, 0xc60ad149b5c7bf27, 0x7b7760fa47aa952c
        .quad   0x8028b73c7973876e, 0xe5398c5557b282a5, 0x0000000000000175
        .quad   0x762aa129c3d8fa8b, 0x3c897d529a863115, 0x6f6423f7adc9a5a4
        .quad   0xebb0ce62416a27b5, 0x96e047e29d02902a, 0x315f1c39ce9d1458
        .quad   0xc95902731dc15283, 0xdff379a28e509f8e, 0x00000000000001d8
        .quad   0x542caac1c62000a4, 0x1ecdadf8d31fde97, 0x38f97e785ca14a40
        .quad   0x15a99a41e15e410d, 0x3a2d6e5ecc7c6580, 0x4d5c189eb266b689
        .quad   0xdbed6c50ec1831fa, 0xd3de394d19e2f3bb, 0x00000000000000b4
        .quad   0x012fa5f4d24075a2, 0x2f86fd68017e6164, 0xb54c91c6901495ec
        .quad   0xef5963865c568391, 0xcccc257f2fff6ca6, 0xe0a2136af49a0551
        .quad   0xd66fde32917a0539, 0x349f8f56dd99cef2, 0x000000000000009d
        .quad   0xc4728b09864efe8d, 0xce50022c7e124e4f, 0x5e77b07d2c20a37a
        .quad   0x1515850847224f57, 0x23e14c4c3d3df6f4, 0x09e94ecd19ea84dd
        .quad   0xb2bfb7fd669e3f96, 0xd6d0a697944d8129, 0x00000000000001c4
        .quad   0xeff3791f5d74ed4c, 0x6901fbf7a4b1a0b5, 0x0c2316383e2622d9
        .quad   0x4d658e4f54a60d82, 0x5f0ff43577d6f3ab, 0x4fe28fe4f8ace253
        .quad   0xf0b7aedc36b8d70a, 0xdc71c934b132f937, 0x000000000000010a
        .quad   0x413b3c715881c18a, 0xc40743ae03ab0199, 0xb6d049c15166f519
        .quad   0xbcbebb6a845c95c5, 0x8f969e8aec770aec, 0xdd91fe65d1797180
        .quad   0xb9af8717a8797648, 0x3bb2f85491fd8878, 0x00000000000000c1
        .quad   0x96d7715e735a8aea, 0x456fa7595aac213e, 0xa49210f8e657f07e
        .quad   0x20146ee4fc2081b5, 0x053783a2566ac05c, 0xaee412bf39e06d11
        .quad   0x64fbabff13bb734a, 0x962ae49aa8d94b98, 0x0000000000000107
        .quad   0xa911564c3a9c750a, 0x27ea97c89c4e9dcd, 0x3e055b5f563de1c7
        .quad   0xfc3923a48735b1f9, 0xc6e22df0425de88e, 0x0bc01ab80aa0029f
        .quad   0xb8ccb902f688dd3d, 0x62e2be28b1fd9a3d, 0x00000000000000c9
        .quad   0x3408da2b1168e584, 0x80db0957304f1c89, 0x54009d6c6e4b264b
        .quad   0x98ee14da248ae614, 0x456c7e56bd1926f1, 0x3f8509d373ba12c6
        .quad   0x0154c5683a66276f, 0xc4d4e5ccd6d26939, 0x00000000000000b9
        .quad   0xd3bfd017347ab845, 0x0705178ea58ac321, 0xce34c9849f239468
        .quad   0x310d82b188bfff96, 0x39964db4cd3139de, 0x2c37825b3eb6d38f
        .quad   0x3311c078de59d333, 0x2713f5847e5ea41e, 0x00000000000000a4
        .quad   0x3403c7c99ff55a76, 0x930a35954c571276, 0x5ea199ae0b1567d8
        .quad   0x05de7d1dc9e2a04a, 0x9300116fda8c33ba, 0x291eba100aaeccc4
        .quad   0x10eeb7aadcbf196d, 0xa5d6ece30b2b99d3, 0x000000000000006e
        .quad   0xfe2e01e6eacdaa17, 0xe456669d4f79abde, 0x266416effa82aa20
        .quad   0x915ab1a4deab2f6b, 0x1437f88ed3fedb6c, 0x00d956e912f0f01e
        .quad   0x97ea45ae0c18889f, 0x895b498b91942728, 0x000000000000008c
        .quad   0xc9a4928f50135e46, 0x590070e1ba7ecadb, 0xe208bf8ac9d1baa4
        .quad   0xa09fb43309341c33, 0x16ee2659276460d5, 0x0ffc7e60f4bb2ded
        .quad   0x2298c1b294e0d704, 0xf1d25b64dfd525cb, 0x000000000000005b
        .quad   0x08bbf3c4944a0fce, 0x2457fc1be50c6172, 0xa98852c839a7554d
        .quad   0xdf71606827516fee, 0x2a8ca824b0a5a922, 0xe97604fe37ac9c1f
        .quad   0x7f737a25ac5820d1, 0x45ecef96415e7a22, 0x00000000000000c6
        .quad   0x672a5bdd5a11548a, 0x6da35f31a68d7fff, 0x7319c45034dfab1a
        .quad   0x009b83704f6edc3c, 0xbcc3b893054a89e7, 0xf72f4d8ed51acf77
        .quad   0x377671bfa31898d8, 0xb95bbb48b4d666eb, 0x000000000000007a
        .quad   0x47b39011a72b675d, 0x394ca1939e941741, 0xb050cbf8c3b5e467
        .quad   0xc505bd66e0a91ee8, 0x454448a88d6fd9e8, 0x8a3ce7d04e8b86ac
        .quad   0x288295b0237f7210, 0x727c55c93c4b3eec, 0x000000000000004b
        .quad   0xfd53be9fb15f32cb, 0x38737166afad674b, 0xa088803e805e631f
        .quad   0xf517456f7bbc49db, 0xe94b66c030256701, 0xc14f66dd1ddd86db
        .quad   0x755eaf08a29a1679, 0x275a3c3ff42b2526, 0x00000000000001eb
        .quad   0x223b931496a3ae34, 0xd3b075652eb7fe66, 0x797d1eb6f9ee2d8f
        .quad   0xbb66f4e9661e7735, 0x717b9597386a6335, 0x9ae9bf230dd8cf02
        .quad   0xeb335de26228b4f1, 0xc6963bb4f3ff869d, 0x0000000000000013
        .quad   0xd5e64cca38d4c76a, 0xc4c9f4979a9072a2, 0x5d6af97c4ef4c28d
        .quad   0x18a96c3d10aae6d3, 0xc5414823b602fc51, 0x4de6cabf9ff1a3d3
        .quad   0x91c97f22fc4498c5, 0x0f9c746b8815194c, 0x00000000000001f9
        .quad   0xb670596f9d7a0953, 0x5303366ed6187cd7, 0x69c875ccd74fdc19
        .quad   0xdc20b1a1a1d60f99, 0x6c4fe5f3513194b8, 0xae1a0fa1aede8f37
        .quad   0x57a67b1326200f79, 0xf8564ef2334e8117, 0x00000000000001ec
        .quad   0xe6d240815b497117, 0xbe9bb4ec5578d832, 0xe0449a217ca13a76
        .quad   0x0a530bf1c197b577, 0x4178d88a5ec16d92, 0x93be891fea150e82
        .quad   0x4038b74a3dc9e2f5, 0x7b362182c87ab410, 0x000000000000013c
        .quad   0x788f73cf41956142, 0xe519c2ad545a6c3f, 0xfc8732c98af26449
        .quad   0xa1a5e1ae69363f67, 0x67627cae30ce381d, 0x1b31210a013568cb
        .quad   0x8df0ec1f2c327529, 0x940e9b25e42f591b, 0x0000000000000167
        .quad   0x059e59062ae35a47, 0xefd5bd8415d82ee3, 0x4b618c76376a2703
        .quad   0x79304dc81edad00c, 0x4b72d400c27a7cff, 0xcaf4354c5890ea46
        .quad   0xe1afc54a2358d5de, 0x95c935e15bafc0a8, 0x0000000000000022
        .quad   0x4ff5482899d8f069, 0x087a1242f519fa21, 0xce75265f687cbfb6
        .quad   0xc8e148ae6adde313, 0x9eb6636875ee3b44, 0x37b62c9bc3c6dd90
        .quad   0xac5b4d417694f9fc, 0xd078ef0c02b67803, 0x000000000000004d
        .quad   0xd2af21e2398fc04c, 0xfdee6145107192b2, 0x0c26eb0379c4ca81
        .quad   0x9b47979ce9f9dfc2, 0x95cbab6c549f1010, 0xcecd786a9ee99c7a
        .quad   0x82bd026969d6b697, 0x03bc03a456261998, 0x00000000000001bb
        .quad   0x59c728388f8c1b62, 0xe59b84379f25f8a0, 0x811731d03e88b47e
        .quad   0x08caeb99b91810e1, 0x640ccd50d71eb310, 0x1b2d109717eb0aa5
        .quad   0xaa69d5be5fa07354, 0x492f268dd7cfbdcf, 0x00000000000001d4
        .quad   0x60d5009a09f6ea5d, 0x7aac9af3d7d14811, 0xf194f171a92b4e82
        .quad   0xac480202672a6f95, 0xd61c4ddae1a05ff1, 0xdf28494215e2574c
        .quad   0xd4ff445056752d56, 0xd17f4656da69dece, 0x000000000000005b
        .quad   0xbde50f9d9e22b8ea, 0xe1f8efa11554087b, 0x5684adce67415dea
        .quad   0x5413da3a474d9814, 0xebfa698b2ec3da79, 0x25a29e673ec1a28d
        .quad   0x540fd137b98e3476, 0x2c4d3da61ca86091, 0x00000000000000d6
        .quad   0x3e15217b1c113835, 0x4b49ec51949443ab, 0x40babffd380d326f
        .quad   0xd5da3bbb7edcbffc, 0x32e66f80b052ddaa, 0x857aa8462f649df7
        .quad   0x5f39194a2fd9221b, 0x2e87d7d348ab21a2, 0x0000000000000109
        .quad   0x0b764234d527b274, 0x2c1b65ad8871d3bc, 0x4d9160ffcd0c2f58
        .quad   0xe4b230e7199d9135, 0x3bddea7a8b995024, 0x607b1c65bfc93459
        .quad   0x78aeba85b68a0981, 0x3493d8a4734b94ae, 0x000000000000000c
        .quad   0x2fdddb59b03efb3f, 0x46d61bb64edcd389, 0x2a988fe9f3a90fea
        .quad   0x9664a67a3a638dcb, 0xfa770c30337434d2, 0xe7e2810fe98ae450
        .quad   0x1eedc90ebf4e4784, 0xdfd5b3f61c69d154, 0x00000000000001fe
        .quad   0x09820a4ad442a7e7, 0x90fb1285b20f6963, 0x1820104efc192a00
        .quad   0xe48fc7134e960c36, 0x2c7ee97bd7a02969, 0x6d8fe08783a1ee9c
        .quad   0x15cec5b4b20188d8, 0x1d041153acbe4c3c, 0x00000000000001bc
        .quad   0xc2f14e913451c7b4, 0x773357e7218dd87b, 0xa05eaad2b4f19e9f
        .quad   0x0ea7c72e490a13d2, 0x51ab0b3e43f58ae5, 0xf9f79e22dd227988
        .quad   0x9cfb2467a31a0de6, 0x3c67a05f574d025d, 0x00000000000001aa
        .quad   0xeff145c7a115dd9c, 0x928f27ef8a6bf1bf, 0xe1be9f523724ea40
        .quad   0x42526236d0c39dc2, 0xfba604a748da2789, 0x5312e22808cecc5a
        .quad   0xdfad92fbe49cea61, 0x86dcaf69a47501f7, 0x00000000000001ab
        .quad   0xc734634e0d5ae888, 0x7427e59cefc52858, 0x56e25a7bae3c06ce
        .quad   0x71fccb782bd11a05, 0x7ad456ca35a97c1c, 0xe7ae1eaf3724d94b
        .quad   0xc531d56f3c20f0c2, 0xc9ea01d94472b162, 0x0000000000000146
        .quad   0x74eccb4c0113811c, 0xde3952fb16034bfb, 0xdf46dd6068a94782
        .quad   0x49de71ba99f1deb9, 0x7ab6d2ece715c004, 0xa32c8ae20dc58e23
        .quad   0x0c4413370794f3fd, 0x7b1c691d1341eef5, 0x00000000000000c2
        .quad   0x9062c727dad55927, 0xbec0c24b5885ee2e, 0xd9161b10fe4861d6
        .quad   0x24c724a6509fad52, 0xcbc756251f18c3ac, 0x489cbedc3deb09b3
        .quad   0x2488b60eff9ee5b0, 0x661742967c8486d6, 0x0000000000000062
        .quad   0xf0043f4c2ecbc3d2, 0xd0daeab37f24b8d5, 0x2f67e6c4a0391ecf
        .quad   0x3e2d112f9f045293, 0x5db9788555af8f93, 0x4204c42db6735098
        .quad   0x5e26f314ca13b6a1, 0x36d70d8bcf98cfc6, 0x00000000000000e1
        .quad   0x2419f0d6bd7041b1, 0x20d905eed68e4800, 0xf5e05479dcb81dbc
        .quad   0x8d6d46406f50c655, 0x1e4c992c3849c695, 0x6a4e1a72437b6ace
        .quad   0x7916f42b1499c594, 0xfb30b52ccfd9091c, 0x0000000000000192
        .quad   0x48ab98fdaddd7b86, 0x4dc73cbbcc9b400f, 0x6dea25a0e10bc858
        .quad   0x32af9fa032f2e9d0, 0xf20e66255d26bb0c, 0x6af76ac8777afce3
        .quad   0x9550110fcdd53c14, 0x3df26d95cfd526c1, 0x00000000000000fb
        .quad   0x792dc2c17f2b3ae7, 0xf649ecaecc7bc708, 0x8536da486b59b231
        .quad   0x7346a0c9613ae8b2, 0xcc07c3b370c8f27a, 0xc3da142bb2c87a08
        .quad   0xd0356c721f4a6235, 0xab4b71c3e873523e, 0x000000000000011a
        .quad   0x31c5a05cccc5a963, 0x4e01931ab0a6299a, 0xec652017bbf30a02
        .quad   0x4c87d047251fc8f5, 0xdceaed50053d214d, 0x4b9d2b5b84120a47
        .quad   0xfb10386aecc9c609, 0x9175fe8e8d39982c, 0x0000000000000118
        .quad   0xf28ae0ef8aa9ba31, 0x5d8a74ddedc99483, 0x5a1195df42ea7f7b
        .quad   0x031c1825fd9e9a6b, 0x0e1ced36bb5d603d, 0xa28f9a9d8c8aa5d4
        .quad   0x949a42785762a872, 0x357412340a75b13e, 0x000000000000004f
        .quad   0xd98add8687262ba7, 0x0ebaa509147ceb92, 0xf9e4c11e5288decd
        .quad   0xdaa9ca728173d8e9, 0xc96227f2e1bf601a, 0xa7e5a07716b7e11c
        .quad   0x1fd8a881ee92c006, 0x0d57bb10e9d59f6a, 0x000000000000000d
        .quad   0xe347d062f0b98b4a, 0x169c13fe5ea8f663, 0xc74ecf0226742b69
        .quad   0xb42e536e71297f6b, 0x9425dbc5ee54bc9f, 0x0ab478c448f9b71b
        .quad   0x816d2ba0c04b13fd, 0xa07d51499c736f09, 0x000000000000003a
        .quad   0xd0f0e3b0d17d3806, 0xd4b4fab8ab51085f, 0x8b3e56d88d2950ab
        .quad   0x8af3f8c1dc6c0a4a, 0x160731f3ad47d62a, 0x2943ddd4669cd83f
        .quad   0x0535c19985d0859e, 0x0cbb291c9fd0be02, 0x00000000000000bc
        .quad   0x6a505bc3f0a7c8be, 0x02cdb5fa40158ca2, 0x3d21a3ea34575e52
        .quad   0xce3708089534d1cd, 0x88a20e53ecc2455a, 0xccb6500b394992cd
        .quad   0x4692c3010e39a868, 0x4101ce0f71e61aa8, 0x0000000000000109
        .quad   0xf2dd957c98f8269a, 0xcb572b41f422268b, 0xf546e497b7bbfcd8
        .quad   0x820c12546b061f36, 0x7cc109870feaf837, 0x1997423b9c37592b
        .quad   0x379b7f2481577bd6, 0xe9a4e7e8d35c1aca, 0x0000000000000029
        .quad   0xfae8d351a02da17b, 0xda619086cce24270, 0xae603f6853894369
        .quad   0xaf6fd818df3a423d, 0x04009c4f0c066bcb, 0xbb03a879ace6c255
        .quad   0xcae8dcaff186184b, 0x42e40ead9c77d561, 0x00000000000001fd
        .quad   0x66242fecc9f800fe, 0x6a46e1af65bea9aa, 0x669ce56b6eaf0730
        .quad   0xa6cd7c78af102463, 0x38733ef067bb28dc, 0xba76a69af2b39f0d
        .quad   0x96cd50d025b3a144, 0x57f177cee917d52f, 0x00000000000000f6
        .quad   0xbc86032ab6d014ea, 0x6ec3f1d1c9400c36, 0x32bf3685e1c42d86
        .quad   0x01d4a0d6d2f11117, 0x2ba5274c236324e7, 0x36e6d288171bc34d
        .quad   0x291bf0f855830fd8, 0x5f4f1ca54d95e0eb, 0x00000000000001cf
        .quad   0x79371b71bdab12c1, 0x227392c237cb54dc, 0x5ae210b51c4ab6da
        .quad   0x3e6ce1534a37a341, 0xf57ed256ac80623b, 0x91b7bfb4d634da8b
        .quad   0x9c3f20e8cb4fc316, 0xf295c7e71e6e8fc8, 0x00000000000000e4
        .quad   0x3d7edc73ffd02595, 0x0cd7269755a15f4e, 0x51e8af3c9c38b566
        .quad   0x83517aef6584d725, 0x165820ca444d5411, 0x34f2800f997aa190
        .quad   0xdf918c030360f49b, 0x4ca5fd799d60a3b0, 0x0000000000000120
        .quad   0x8359c8b67be95756, 0x575efb4f8680ea36, 0x57a959d1dc13b9e4
        .quad   0x7d9a2437b5f5f84c, 0x66410ef4c7529599, 0x63b49ae3ffd46aaa
        .quad   0xbf91898fbec0c3aa, 0x302ca0bdf1db8223, 0x00000000000001a2
        .quad   0xa628dedf2c6fe71a, 0x547bc3b7a266421d, 0x45298765e6a95409
        .quad   0xb5b9f90604cae3c3, 0xf400da37bedd9044, 0x6679c79860a58557
        .quad   0xbee60dc34dc67256, 0x6590efa0a1fc9237, 0x0000000000000060
        .quad   0xaa6a6e0eba6713bb, 0x3aa6491251c4d386, 0xc71ad8f868a3968e
        .quad   0xdef45a427022bef8, 0xfabeae6ff7db9004, 0xd760d2cd232cb56d
        .quad   0x5322dfd4db358e27, 0x0e457566e78ba792, 0x0000000000000035
        .quad   0xb9561514c4ce05c4, 0x093ac4756e68a336, 0xff20843daf4bbf68
        .quad   0x91ea0cd7c0c55b76, 0xca293989f75c7198, 0xc64ee98ac41f8b02
        .quad   0xd990e602fe55f941, 0x4c736ff48a4bf108, 0x00000000000001f5
        .quad   0x698a68921e23fce6, 0x8fcbf998c4eb5110, 0xc01dc8786dc3111e
        .quad   0xdf4b7d1dff468e1c, 0x0a2b090fcbfa1353, 0xa7cfa25261660c6c
        .quad   0xa73ee2c561a00494, 0x3f1d88d574756245, 0x0000000000000169
        .quad   0xbc64a7490d92404f, 0x9eab7c5f4d87184b, 0xc7d5ff42bdbc3fe8
        .quad   0xebd0a9662fde51b4, 0x32f000797599b170, 0xbe22d68208a9f1da
        .quad   0x4a26d83f5ec237df, 0xe179a1bc1d5519c8, 0x00000000000000fd
        .quad   0x96312332d4cecd4f, 0x9d02dda1747cd787, 0xb2a4613ca2cf88b1
        .quad   0x2cb2277eb376d34c, 0x252219a025b081e6, 0x67bdab2b9873fdf5
        .quad   0x52bd704e9c39b1f3, 0xf05fd797af30dcd6, 0x0000000000000111
        .quad   0x10de1fe2bd4bfeb0, 0xe9a36973bbc584bb, 0xa674ec06939815e8
        .quad   0x49493fe09ece88da, 0xa033bcaa1e269188, 0xc6a02d9583b3188f
        .quad   0x45b2cdefa97e0c44, 0xdf842361382b32a5, 0x00000000000001cb
        .quad   0xaaa538f69f5cb7f3, 0xc9e943f5993bf56a, 0x6a61a15a24d043b5
        .quad   0x2b903a532cd96918, 0x20133328e5793170, 0x4b5b0f7d6df34bab
        .quad   0x85b170ccea4ad19d, 0xfb9652628635dc4a, 0x0000000000000155
        .quad   0x8fd3e2cd86376214, 0x446ae7c55947267a, 0xe2e434301642f622
        .quad   0x33ab93a50112ad06, 0xc8ff4f957a5c9cd6, 0xecf52534cf63c770
        .quad   0x5e9e35bf322db4ea, 0x7c9a08a81a47d1dc, 0x00000000000001ff
        .quad   0xd585f4074c55c145, 0x87dd251d88416fc2, 0x809450629644510d
        .quad   0xbec4ca77e1c30d3b, 0x5f08e45e9190d0ea, 0x33f746cf26528e8d
        .quad   0x6dd0dc83cd66b5b7, 0xb6bef6b9f9d1aba2, 0x0000000000000170
        .quad   0x95f010017f658466, 0x63c59c1fb1851288, 0x45bec925d487f211
        .quad   0x56e3a167791d5bb7, 0x62b7c239a9531658, 0x7634c3ca876fed9c
        .quad   0xbcc8cf5a15ea0724, 0x75f2abd91683d175, 0x0000000000000040
        .quad   0xc190cfdcf4a4ee33, 0xb772c85ed81abd14, 0x48e5b87339a3a468
        .quad   0x37db54f4dac14ce6, 0x577572a43415a7ba, 0xdb6bc8043ec56b30
        .quad   0x5ecf3ef5bef5c65f, 0xb5fb8f30512c81cd, 0x0000000000000083
        .quad   0x420dc6453f463834, 0xbf3dba7c384b142c, 0xad0abd610d5f209b
        .quad   0xb3d2a9a5daac1ef0, 0x11a7a8a2f4818627, 0xf5314b45f9fd13d1
        .quad   0x3f5513e9cc9434b1, 0x5697a2f177afddf7, 0x00000000000000be
        .quad   0xc7963904660eb4fb, 0xaa37df5bfa05c60f, 0x217614a3928d6792
        .quad   0xf9a3302f94841920, 0xa509ffb65ad4e801, 0x0960a7e7fe12f9d9
        .quad   0xaebd8cc9f4fa1bcf, 0xaa3d534a33c684ca, 0x00000000000000fc
        .quad   0xf166b19bd3e71b65, 0x1d9171e96413c785, 0xbcd63993033af581
        .quad   0xdd4025b3595bfa30, 0x32b3ec663a03a19c, 0xaca88d0b32e6888a
        .quad   0x8a9e9311837dcf15, 0xad41b1d0cde0ef93, 0x0000000000000107
        .quad   0xa65ea8332bbce0e0, 0x27498ca6323caa94, 0xa2d491fa5a9243eb
        .quad   0xb9c3779d1e495252, 0xd3b33aef42c5c0c0, 0xb33b3de9cb44bf90
        .quad   0x4c4101aa32c4f822, 0x98ab7f51b8a7f9a9, 0x000000000000011b
        .quad   0x45bb687fe36ab4e8, 0x57736834f8077f55, 0x4d10c08eef82ff18
        .quad   0xdca86e2c370696c1, 0x9c0ee9e312b5cfd7, 0xe151546866b34392
        .quad   0x229714ed84b6701c, 0x6ff1ea3259eca511, 0x0000000000000056
        .quad   0x5dbfec6f571ba3d3, 0xd17d7c70d06ddaad, 0x145a92062860a6fb
        .quad   0x05bdaeb7edb8b36b, 0x4ca72f246bddef44, 0xfbba3d1b3daedfac
        .quad   0xecbab9f95c19625f, 0x01f383bfbe7ccf84, 0x00000000000000e3
        .quad   0x644d382a31c21194, 0x1a4a6e944e042a35, 0x55d1b59a3e6612b7
        .quad   0xd53d34e2d72476c3, 0xd96e302333e17d7e, 0xa7e29e7c935bbbdc
        .quad   0x3e48eb031954bc51, 0x985443faa2123ed6, 0x00000000000001cc
        .quad   0xeef23363ee6ff46a, 0x18ed62c41d4f11d1, 0xdbfe28239561fd2e
        .quad   0xc85cd75b52fb1d3d, 0xa66003bba65808db, 0x8f51ceefdc457fc6
        .quad   0xacab0133de3d0573, 0xb4efdc545d16beb0, 0x0000000000000167
        .quad   0x4fd9ef2da40be30c, 0xde3670779de141a2, 0xdfde789afbbbf73d
        .quad   0x82c10f072ded1a65, 0xadc19a8d892333b7, 0x9a0151e2e05faa61
        .quad   0xa6a71a0c18edc22d, 0x7c8b349b32574a90, 0x000000000000012a
        .quad   0x6c0c06d5d5a2154d, 0xdcacb5ee7eeff53f, 0xead82dba40c0ca09
        .quad   0x61eba1816b545952, 0x20512227d6d7fa5d, 0x15ad80c2a315dec9
        .quad   0xd819efb08cc12c06, 0xc12e827c51fa9862, 0x000000000000016f
        .quad   0xba1de6289fd3320a, 0x1b795e35de3878c8, 0xcd70d3475ddcd890
        .quad   0xc49898756c9073ab, 0x91d1263999c1cfaf, 0x5228a049e0320e97
        .quad   0x7fe70b81b73aeb9a, 0xa351cb66aa34443b, 0x00000000000001fb
        .quad   0xf04fc6d6680bee69, 0x5aea3047fff29c15, 0x1fa7bcb2ba4682e6
        .quad   0xfb3c29ae04531779, 0x246f8f6c422011cb, 0xda096019c87c089c
        .quad   0xfdd5c514cdffed3e, 0x932c472bb78abcb2, 0x00000000000000c0
        .quad   0x8fd6e9c38a93cb61, 0x233ba26d9f5a7183, 0xf291a5411a69706f
        .quad   0x618401e447b6181a, 0xcbb36722fe1c5dd2, 0xe1880989813cb687
        .quad   0xc71ce87c6ecb780f, 0xd08fb5bb7bd92179, 0x000000000000018f
        .quad   0x3a1c08b246bf49d5, 0xfd3f0af823462fe1, 0xa658b2ce3e397a7f
        .quad   0x3a623eb70c58560d, 0xcd64e672d7663ecd, 0x2b9ece454a386165
        .quad   0x1a35a92eac15de73, 0x54146078a413ed64, 0x00000000000001c0
        .quad   0xd4528afbff63c0ae, 0x08ac60a2871ea71c, 0x2a15271d23ab8059
        .quad   0x0d95e2550db1d3fb, 0x95b506190b639f50, 0x575df55a9e7ae0bf
        .quad   0x03df8b1c49b4ac17, 0x3ed50a265633c7f4, 0x0000000000000190
        .quad   0x3ecefda853114ede, 0x2d130c1c324b9a2b, 0x97cc03582e4b241d
        .quad   0xb4d70c66d02ebb2a, 0xe0f96f59363b351c, 0xde720f39a00cd679
        .quad   0x7a2009a476a9f8df, 0x39006f440f356824, 0x00000000000001d7
        .quad   0x77345e67b9a3c84f, 0x221c26f294ad708b, 0x81687541464662a8
        .quad   0xf0d1e28001ea961d, 0x59c139fe2ade0b97, 0xda0f407ef91079a4
        .quad   0x88e8126bb61c2581, 0xb8d09f5d94448858, 0x0000000000000049
        .quad   0xbcb5dd9d5560af47, 0xaac4c39591174155, 0x9daa25f36904c8e3
        .quad   0x4a68218ee229ab4c, 0xc58ab2e54f2a2cde, 0xfa08559d265582fb
        .quad   0x02e6fed5fe545377, 0xf04ce885d455bc11, 0x0000000000000075
        .quad   0x78916b6ec02881c9, 0xffffa8db87a508f0, 0x4d4428c8883d20c9
        .quad   0xac1c208278732e56, 0x6b1637d80621baf1, 0xb97a0d45c8ccce28
        .quad   0x070e53ccdea1fde4, 0x24e7c68658860e0a, 0x0000000000000039
        .quad   0xf9d4d3337a9ede27, 0xdb22230dc807eb29, 0x1e9661ccf1ee6fb9
        .quad   0x384e741610fbbf14, 0x0f62acedd13125ee, 0x0dfa3d6bd0cc8465
        .quad   0x8d8f3095f49e6a84, 0x6971a49fcb708a6f, 0x0000000000000068
        .quad   0x59520ae5fd68d6fd, 0x643153d7b9f59bdd, 0x731386d68523ce7f
        .quad   0x6ff5699d1893e691, 0xdc8dfd0b8fa7d45b, 0xc9312f4b65844336
        .quad   0xec21a5b59caaa352, 0xbd3f29b2fbe183e8, 0x0000000000000190
        .quad   0xfec5c8071425ae2f, 0x408e9a6209ea3984, 0xd41667b511f3af06
        .quad   0x516b3bdb2b6e76fd, 0xb973da0ddc7a64c3, 0xdcb998e894cccb13
        .quad   0xca165cafa5965b1e, 0xefc43bbca7e8006a, 0x00000000000001e9
        .quad   0x4f697fceded78c90, 0x909f72061b696a1d, 0xd4555e81193cc10e
        .quad   0xac56bbf978e15e32, 0x8fc9821d11b943c3, 0xd5fff9efe6e89898
        .quad   0xdabc1c86823cf71e, 0xc0d382f46cfa4d1a, 0x000000000000013d
        .quad   0x51f0ea73015d45ad, 0x6fd8c83d605cba3b, 0x93fbdf807d432db8
        .quad   0x5634d9db1e83610f, 0x9aa206b1584cdb7d, 0x215cbeb2a968ba29
        .quad   0x8a739de7e068e3e5, 0xcc96e4c7b24aa4c5, 0x00000000000000a0
        .quad   0x087bde13031f35bf, 0xd44564599e5615df, 0x77186cec8531d0b3
        .quad   0x7fea9d64c1b102fd, 0x99200ad1315da7b2, 0x93db5077866c35a2
        .quad   0x2fa486d9aa96e451, 0x46f9cd69af395130, 0x00000000000000f0
        .quad   0x05ffe7dad3b43f19, 0x9d3bd642a51694b7, 0x43555eac015b0e5c
        .quad   0x2d4244297efa5dc6, 0x63b8589e9c37a362, 0x84b01370c9a68db2
        .quad   0xbd596582701df84d, 0x8901554185b6cbef, 0x000000000000010d
        .quad   0x6e7f81002fbd7e2d, 0x29cda1c24d580302, 0x354f18b0bb4a45cd
        .quad   0xbb1120d5aa0f1a2f, 0x60598446fd332a98, 0xff1cd4c938743784
        .quad   0x3db9ad233d541261, 0x8c6cc700b0ea4798, 0x0000000000000066
        .quad   0x5bfc4cfd63c6e22e, 0x3d072f91ea967b0a, 0x1aa10789a051e16b
        .quad   0xb89fc8da86b7f50a, 0x99e0c604f94a43d6, 0x8e70ca4e30be59a6
        .quad   0x3f217f16fb0e75d1, 0x3dd04f2656b458bf, 0x00000000000000d6
        .quad   0xbb30d68c8a5ba875, 0x0486df6de735e2e9, 0x0ccaeae8a702add8
        .quad   0x9fdbc0736c56f4bc, 0xff1d0524df480646, 0x002ce9c7163fefc9
        .quad   0x70c39fdbebd39d9f, 0x9e8515107bb54900, 0x0000000000000165
        .quad   0x22a2f1e23ba40806, 0xaa5387beed7d98ee, 0xb033d5e2550732fa
        .quad   0xdcf9147a2ccbaae2, 0x6da85ff7f2fa52ae, 0x8eb5c88a96798607
        .quad   0x054d4a67b3200195, 0x7da2afa862e4c000, 0x00000000000000ce
        .quad   0x7fdc2cbaf337c1b1, 0x42c1de2fb5ab001f, 0x57c8a3d8bba51926
        .quad   0x85e2feaaefdaee50, 0x192b0017980ca030, 0xa02ab78431a8301f
        .quad   0x6b01d2fbfbfcddab, 0x232613ab8df2ed0e, 0x0000000000000096
        .quad   0x3c01d9975ebe2da7, 0x6ec0608bde564d09, 0x3d118edfaaaf9fe7
        .quad   0x7441dd7deb79a06c, 0xccdc71853014dbd8, 0xf557a4d103fa3fcd
        .quad   0xeb9f1476d6f48185, 0x37b139a47579a15c, 0x0000000000000007
        .quad   0x31c6150382324753, 0x32fe27afd804f594, 0xa39da3634607d0ec
        .quad   0xc76de46e94af4dcb, 0x7b1b9603ef6ab09b, 0x9aadf9a6fc752214
        .quad   0xfebee70d77defb3a, 0xa23de687412cab6b, 0x00000000000000bb
        .quad   0xb1cc1cac103f9a5a, 0x4e4fcad70817b850, 0x75c89a0910ab6794
        .quad   0x905f949738fe6a8d, 0xc08b1272e8ae98dc, 0xae9c150d9a76951f
        .quad   0x1cbc9aa6a6e62c05, 0xc89a1b8d0d6d2f65, 0x00000000000001a5
        .quad   0x28079f1619ca0092, 0x1cf4949551e41ec6, 0x55ab984f44df2a85
        .quad   0xa0ea11c82ece8b4b, 0x660f277e9207c08e, 0x3d5aa1e377a819dc
        .quad   0xb559cf90f589fc35, 0xe149c3131a3dbf06, 0x000000000000014a
        .quad   0xc041df27fd3221b6, 0x0fc49fbec443c1ab, 0x14d164ce5f8a4007
        .quad   0xddcd103f961a7913, 0xe03035be906b0412, 0xf3b4a58b6fa652f1
        .quad   0x5b7effea962b3ca9, 0x3d9152057dcabfe4, 0x0000000000000170
        .quad   0xe5c92778eef59b15, 0x920b461b9496646b, 0xbdd293de0a287e0b
        .quad   0x1436da7433a436c0, 0xd53244498bea0bf1, 0xf3d7901313054856
        .quad   0x1e60ffcbcf2f222e, 0xdbe15cfb397cc167, 0x000000000000009d
        .quad   0x5ad7baed5bf63589, 0x25c8e534788f41c0, 0xb1b14180a01ca8ac
        .quad   0x5dd9452462fdd24b, 0xd341a284f446b149, 0x60d8f92e434b98dc
        .quad   0x9762820fe2a46e71, 0xe009c2359e7cb19a, 0x0000000000000056
        .quad   0x391b90ca22cebd61, 0x3739a8f0ecf26002, 0xe860c8156d6341c3
        .quad   0x375bacf0271750ea, 0x770fb283aef93f35, 0x882099f191539be8
        .quad   0x2044ee7c1a37a4cd, 0x59fa7d1ba0ff7e7f, 0x00000000000001d1
        .quad   0xb2805b1511055bd4, 0xdd1e762588535365, 0x93977243ae788f66
        .quad   0x0ee939cfd6517cad, 0x7d3a529e085e30fe, 0x4eb55483edc0f228
        .quad   0x5c33eb2175ba0cf2, 0xf6eda768d64f6b5f, 0x00000000000000ec
        .quad   0x532e4eaccfe4471c, 0x2249e22a29974155, 0x406b16b7687c91bd
        .quad   0x167c2fbca86b1062, 0x811746ca2819fa26, 0xe77a7f00c1fad03c
        .quad   0x9da728c4d7a77fb2, 0xdc9b38afaee7c444, 0x000000000000002a
        .quad   0x69a7273b123c6148, 0x0d8873abdea7ecb1, 0x360f94d75e981b01
        .quad   0xd71ba92335364224, 0xb077a84f3f95815c, 0xf78dd4b87135a1d0
        .quad   0x07fc7e68d3174858, 0x873908286799601e, 0x0000000000000001
        .quad   0xc38ab8b92eb62767, 0x58f92b0de962bc76, 0x0cd8e86b9db4790e
        .quad   0xf4d1130f5301ec03, 0x917445b3037e4b8c, 0x4370b6e855155f77
        .quad   0x997edea6cbfd99d0, 0x9d84028465a5c851, 0x0000000000000115
        .quad   0x78cc2a884320c212, 0x8e2e23ace0a30dfb, 0x96898d77bb0c9fa9
        .quad   0xc2582f335f390204, 0x367a68acd925a71a, 0xc1cbb71e809725a3
        .quad   0x2b3172b5f18b304a, 0x86f59ba31250a319, 0x00000000000001bc
        .quad   0xcd6562d89a21cd8a, 0xc332868d8aa730dd, 0x9ed01a0630901db8
        .quad   0x9aa7e2521ab7ef79, 0x9eb15ce150e16d43, 0x4e5201fa80d79319
        .quad   0x439b670cf45a847f, 0x99a65c1b92b2143a, 0x0000000000000178
        .quad   0x907b1ccf746e73bb, 0xc387568e4ce5e30c, 0xc09a899ceb7275de
        .quad   0xdfe00168fb6a3a8a, 0x4093f05afcd4f094, 0x0beac09ac90aff92
        .quad   0xa12c3c9bc7f80384, 0xf1f0a7b9214e20fc, 0x000000000000011b
        .quad   0xc07fc154d99c8e2a, 0x4f618fb2a74bae4e, 0x2dbdf02252d980b7
        .quad   0x3b76dd55703278ec, 0x93f232ee68089856, 0x74c691d01b753fbd
        .quad   0x685f282b49eae8f2, 0xe6c72575ea7a6026, 0x0000000000000086
        .quad   0x612e6bbd3810363b, 0xeb382d15704518ae, 0xb7ce09d069627de6
        .quad   0xf3da09bc9611e88f, 0x13edd6a971e8fd71, 0x41fad8271245a7a4
        .quad   0x845345df0ce9158f, 0x25ce5908144bfe8a, 0x0000000000000135
        .quad   0x22c12296f920843a, 0x4204a925e431f181, 0xa13b4e1c11f1b4af
        .quad   0x2410fe3c3fc733cb, 0xd99997089b01dd76, 0xf8db6212d22b2191
        .quad   0x110533e680595e22, 0x4a2e20d59309fe06, 0x0000000000000032
        .quad   0x81c8e75b018086e0, 0x0b8d17ca260de73d, 0x00e196a95b8b1fd6
        .quad   0xeb47c834574e906f, 0xd6cb52dc098d5e57, 0x2ac15f216f6efb3c
        .quad   0x058b2917d1eb77cd, 0x7851a2d4c1ea757e, 0x0000000000000042
        .quad   0xbb1282b9eefdd469, 0x0d208cf3b8f70c10, 0xa451626a4d8577f7
        .quad   0x3641daa3b81eaef1, 0x3ac48b837beb3ab0, 0x273077889cc316b8
        .quad   0xb5c682a05800f602, 0x7b97d8eb2c6ff236, 0x00000000000000d9
        .quad   0x3e1476351a083970, 0x5c0a0a4414eb2fe7, 0xab6cd8f0e458648a
        .quad   0xb4ced8226c33be74, 0x4d97d3fddfa4ff67, 0xb844eaa5c5e8a688
        .quad   0xd22e205821bb328c, 0x01cc58366d08f1c4, 0x000000000000018b
        .quad   0x6760a8f07a5397d0, 0x3e1905f3d6d67601, 0x5ab6898923d9f4ee
        .quad   0x2fea56ccb4731308, 0xebc8d5c0561c0d58, 0xda9051b7de4dee77
        .quad   0xf70f4b23dcdb303a, 0x9cc2caebe7bddf3b, 0x0000000000000169
        .quad   0x2b90f1a5da5ec756, 0x3fced49ba3d243c5, 0x768dfff58f4f66a5
        .quad   0xe463c95862ea1bb0, 0xd1a8851c6d943ebc, 0x9e4f739933c149ee
        .quad   0x22dfe3a22245d122, 0xad96883289b39b19, 0x00000000000000cd
        .quad   0x4807a4813ca18c27, 0xce7943f5e2613632, 0x8a7ce5a8f33f561d
        .quad   0x78f750af5715ba1d, 0xc1b4f4b519dae9f0, 0x8b82b1db567d2f4d
        .quad   0x0eaf8edb3a93698a, 0xfdaa2cf05373d094, 0x0000000000000157
        .quad   0x373fd7e58a754d93, 0x91c997939d3d1560, 0x4a22b666c24da90f
        .quad   0x6ec6149c56bb8378, 0x2f5f697ec1ee5f8a, 0xa420000894539072
        .quad   0xf628530314ef206d, 0x435e2edcecc7b50a, 0x00000000000001bf
        .quad   0x216cdb79da4427c9, 0x5d9d768701024515, 0x126c575c4442168d
        .quad   0x7193487eaeaa50f2, 0x317a55b13bb2b495, 0xe5a96b0d5c91acf3
        .quad   0x04213aaddceca4e3, 0xc8a802cdc13bf4ad, 0x0000000000000113
        .quad   0x9b1cfd3b5cbc6154, 0xff8887245c8c93de, 0x987575c9af7c04de
        .quad   0x1f5f9edf6690194e, 0x5e5c1372b26ebaa9, 0x5444652f8cfcf661
        .quad   0x1a5fb9da85b9125a, 0x1604a4cd634c9b8d, 0x00000000000000b3

// -G
        .quad   0xf97e7e31c2e5bd66, 0x3348b3c1856a429b, 0xfe1dc127a2ffa8de
        .quad   0xa14b5e77efe75928, 0xf828af606b4d3dba, 0x9c648139053fb521
        .quad   0x9e3ecb662395b442, 0x858e06b70404e9cd, 0x00000000000000c6
        .quad   0x77416b89602e99af, 0xcac38f795d8d3dbf, 0x3aaf46fec052f89e
        .quad   0x68118d66a10bd9bf, 0xe85042e8d8c199d3, 0x670abbb6a864bb97
        .quad   0xa375a04bd382e426, 0xc6d6958765c43ffb, 0x00000000000000e7

