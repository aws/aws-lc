// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery-Jacobian form scalar multiplication for the P-384 generator
// Input scalar[6]; output res[18]
//
// extern void p384_montjscalarmulbase_alt
//   (uint64_t res[static 18],const uint64_t scalar[static 6]);
//
// Given a scalar n, returns a representation of n * G where G is the
// standard generator of the NIST elliptic curve P-384. The output is in
// Jacobian form with its coordinates in the Montgomery domain, like
// p384_montjscalarmul_alt: if priming indicates Montgomery form, i.e.
// x' = (2^384 * x) mod p_384, the triple (x',y',z') represents the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0. If the result is the point at infinity (the scalar
// is a multiple of n_384) then the output has z coordinate zero. Any
// 384-bit scalar can be used.
//
// The method is the folded signed multi-comb of BoringSSL (after Mike
// Hamburg, "Fast and compact elliptic-curve cryptography", Section 3.3).
// The scalar is reduced mod n_384 (one conditional subtraction) to k, and
// folded to kf = n_384 - k if k > (n_384 - 1) / 2, else kf = k, the final
// result being negated in the first case; so kf < 2^383. With
// u = kf DIV 2 + 2^384, the odd number kf OR 1 is the signed-digit sum
// sum_{p < 385} (2 * u_p - 1) * 2^p. Position p = 49 * m + 7 * t + i
// (t, i < 7) is tooth t of block m (m = 0..7; 7 teeth, 6 for the top block
// m = 7) at iteration i, and the comb computes, for i = 6 down to 0,
//
//   acc := 2 * acc, then acc := acc + d(m,i) * G for m = 7, 6, ..., 0
//
// starting from the point at infinity, where d(m,i) is the signed sum over
// the teeth of block m, sum_t (2 * u_{49m+7t+i} - 1) * 2^(49m+7t), so that
// acc = (kf OR 1) * G at the end. Then G is subtracted if kf is even, and
// the result negated if the scalar was folded. Flipping all the teeth of a
// digit negates it, so the table holds the affine points d(m,i) * G (in
// Montgomery form) only for the digits with top tooth +1 (32 for the top
// block, 64 for each other), indexed by the other teeth; a digit with top
// tooth -1 uses the entry of the complemented other teeth, negated. Folding
// keeps every accumulator value distinct from the point added to it (as in
// BoringSSL), so no mixed addition is a doubling; the point at infinity and
// opposite points are handled by the mixed addition.
//
// Each table lookup scans the 32 entries of the top block's row or the 64
// of another block's row in full, so the timing and memory access pattern
// do not depend on the scalar. The scan is interleaved with the point
// operation before the addition that uses its result: one group of four
// entries after each multiplication or squaring of the local doubling and
// after each of the first 16 field operations of the local mixed
// addition. The field multiplications and squarings are calls of local
// copies of bignum_montmul_p384_alt and bignum_montsqr_p384_alt.
//
// Like bignum_montmul_p384_alt, this version uses only the base x86-64
// instruction set; the table scan uses SSE2, which every x86-64 machine has.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjscalarmulbase_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjscalarmulbase_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjscalarmulbase_alt)
        .text
        .balign 32

// Intermediate variables on the stack: the accumulator, the selected table
// entry (the next point to add), the accumulator minus G, the scalar word w
// (7 words), the result pointer and the masks for an even and for a folded
// scalar. The offsets are written as numerals since the AWS-LC FIPS
// delocator rejects nested expressions.

#define ACC 0
#define TABENT 144
#define TMPACC 240
#define SCALARW 384
#define RES 440
#define EVENM 448
#define FOLDM 456

#define NSPACE 472

// The comb digit of a block. %rax = the 64 bits of w from bit 64 * q + R,
// [%rsp+LO] and [%rsp+HI] being words q and q + 1 of w, has tooth t of the
// block at bit 7 * t. The T teeth (7, or 6 for the top block) are gathered
// in %ecx (tooth t at bit t). The table holds the digits with top tooth
// set, and a digit with top tooth clear is the negation of the one with
// all its teeth flipped. So %r9 = 1 - (top tooth) is the negation flag, the
// entry index is idx = (%ecx XOR -r9) AND (2^(T-1) - 1), and %r8 = idx + 1
// (the routines select entry %r8 - 1 of the window, nothing if %r8 = 0).

#define combtooth(S,T)                          \
        movq    %rax, %rdx ;                       \
        shrq    $S, %rdx ;                         \
        andl    $1, %edx ;                         \
        shll    $T, %edx ;                         \
        orl     %edx, %ecx

#define combsign(T,M)                           \
        movl    %ecx, %r9d ;                       \
        shrl    $T, %r9d ;                         \
        xorl    $1, %r9d ;                         \
        movl    %r9d, %eax ;                       \
        negl    %eax;                            \
        xorl    %eax, %ecx ;                       \
        andl    $M, %ecx ;                         \
        leal    1(%rcx), %r8d

#define combdigit6(LO,HI,R)                     \
        movq    LO(%rsp), %rax ;                  \
        movq    HI(%rsp), %rdx ;                  \
        shrdq   $R, %rdx, %rax ;                    \
        movl    %eax, %ecx ;                       \
        andl    $1, %ecx ;                         \
        combtooth(7,1);                         \
        combtooth(14,2);                        \
        combtooth(21,3);                        \
        combtooth(28,4);                        \
        combtooth(35,5);                        \
        combsign(5,31)

#define combdigit7(LO,HI,R)                     \
        movq    LO(%rsp), %rax ;                  \
        movq    HI(%rsp), %rdx ;                  \
        shrdq   $R, %rdx, %rax ;                    \
        movl    %eax, %ecx ;                       \
        andl    $1, %ecx ;                         \
        combtooth(7,1);                         \
        combtooth(14,2);                        \
        combtooth(21,3);                        \
        combtooth(28,4);                        \
        combtooth(35,5);                        \
        combtooth(42,6);                        \
        combsign(6,63)

// Stable homes for the table pointer and the iteration counter. The local
// point operations preserve %rbx, %rbp and %r12-r15.

#define tab %r12
#define iter %r13

S2N_BN_SYMBOL(p384_montjscalarmulbase_alt):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version, saving
// the callee-saved registers %xmm6-xmm12 used by the table scan.
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        CFI_DEC_RSP(120)
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVEU(%xmm10,64)
        CFI_STACKSAVEU(%xmm11,80)
        CFI_STACKSAVEU(%xmm12,96)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_standard)
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOADU(%xmm10,64)
        CFI_STACKLOADU(%xmm11,80)
        CFI_STACKLOADU(%xmm12,96)
        CFI_INC_RSP(120)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmulbase_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmulbase_alt_standard)

Lp384_montjscalarmulbase_alt_standard:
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

// Load the scalar and reduce it mod n_384 by one conditional subtraction
// (any 384-bit number is below 2 * n_384): k = s - n_384 unless that
// borrows

        movq    0(%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %r12
        movq    40(%rsi), %r13
        movq    %r8, %rbx
        movq    %r9, %rcx
        movq    %r10, %rdx
        movq    %r11, %rbp
        movq    %r12, %rdi
        movq    %r13, %rsi
        movq    $0xecec196accc52973, %rax
        subq    %rax, %rbx
        movq    $0x581a0db248b0a77a, %rax
        sbbq    %rax, %rcx
        movq    $0xc7634d81f4372ddf, %rax
        sbbq    %rax, %rdx
        sbbq    $-1, %rbp
        sbbq    $-1, %rdi
        sbbq    $-1, %rsi
        cmovncq %rbx, %r8
        cmovncq %rcx, %r9
        cmovncq %rdx, %r10
        cmovncq %rbp, %r11
        cmovncq %rdi, %r12
        cmovncq %rsi, %r13

// Fold: if k > (n_384 - 1) / 2 then replace k by n_384 - k, remembering
// this in the mask foldm (the result is negated at the end)

        movq    $0x76760cb5666294b9, %rax
        subq    %r8, %rax
        movq    $0xac0d06d9245853bd, %rax
        sbbq    %r9, %rax
        movq    $0xe3b1a6c0fa1b96ef, %rax
        sbbq    %r10, %rax
        movq    $0xffffffffffffffff, %rax
        sbbq    %r11, %rax
        movq    $0xffffffffffffffff, %rax
        sbbq    %r12, %rax
        movq    $0x7fffffffffffffff, %rax
        sbbq    %r13, %rax
        sbbq    %rax, %rax
        movq    %rax, FOLDM(%rsp)
        movq    $0xecec196accc52973, %rbx
        subq    %r8, %rbx
        movq    $0x581a0db248b0a77a, %rcx
        sbbq    %r9, %rcx
        movq    $0xc7634d81f4372ddf, %rdx
        sbbq    %r10, %rdx
        movq    $0xffffffffffffffff, %rbp
        sbbq    %r11, %rbp
        movq    $0xffffffffffffffff, %rdi
        sbbq    %r12, %rdi
        movq    $0xffffffffffffffff, %rsi
        sbbq    %r13, %rsi
        testq   %rax, %rax
        cmovnzq %rbx, %r8
        cmovnzq %rcx, %r9
        cmovnzq %rdx, %r10
        cmovnzq %rbp, %r11
        cmovnzq %rdi, %r12
        cmovnzq %rsi, %r13

// The mask evenm for an even folded scalar kf; the comb computes the odd
// kf OR 1 and G is subtracted at the end if kf was even

        movl    %r8d, %eax
        notl    %eax
        andl    $1, %eax
        negq    %rax
        movq    %rax, EVENM(%rsp)

// The scalar word w = u = kf DIV 2 + 2^384 (7 words), so that
// kf OR 1 = sum_{p < 385} (2 * u_p - 1) * 2^p

        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %r12, %r11
        shrdq   $1, %r13, %r12
        shrq    $1, %r13
        movq    %r8, SCALARW(%rsp)
        movq    %r9, SCALARW+8(%rsp)
        movq    %r10, SCALARW+16(%rsp)
        movq    %r11, SCALARW+24(%rsp)
        movq    %r12, SCALARW+32(%rsp)
        movq    %r13, SCALARW+40(%rsp)
        movq    $1,  SCALARW+48(%rsp)

// Initialize the accumulator to the point at infinity (all zeros)

        xorl    %eax, %eax
        movq    %rax, ACC+0(%rsp)
        movq    %rax, ACC+8(%rsp)
        movq    %rax, ACC+16(%rsp)
        movq    %rax, ACC+24(%rsp)
        movq    %rax, ACC+32(%rsp)
        movq    %rax, ACC+40(%rsp)
        movq    %rax, ACC+48(%rsp)
        movq    %rax, ACC+56(%rsp)
        movq    %rax, ACC+64(%rsp)
        movq    %rax, ACC+72(%rsp)
        movq    %rax, ACC+80(%rsp)
        movq    %rax, ACC+88(%rsp)
        movq    %rax, ACC+96(%rsp)
        movq    %rax, ACC+104(%rsp)
        movq    %rax, ACC+112(%rsp)
        movq    %rax, ACC+120(%rsp)
        movq    %rax, ACC+128(%rsp)
        movq    %rax, ACC+136(%rsp)

// Point at the table and set up the iteration counter

        leaq    S2N_BN_SYMBOL(p384_montjscalarmulbase_alt_table)(%rip), tab
        movq    $7, iter

// Main loop: iteration i = 6, 5, ..., 0 (iter = i + 1). At its start
// w = u * 2^(6 - i), so tooth t of block m is bit 6 + 49 * m + 7 * t
// of w. Each point operation also selects the entry for the next one.

Lp384_montjscalarmulbase_alt_loop:

// Double the accumulator and select the entry for the digit of block 7
// (the top block: teeth at bits 349, 356, ..., 384 of w)
        combdigit6(SCALARW+40,SCALARW+48,29)
        movq    tab, %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjdouble)

// Add the entry of block 7 and select the entry for the digit of
// block 6 (teeth at bits 300, 307, ..., 342 of w)
        combdigit7(SCALARW+32,SCALARW+40,44)
        leaq    3072(tab), %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// Add the entry of block 6 and select the entry for the digit of
// block 5 (teeth at bits 251, 258, ..., 293 of w)
        combdigit7(SCALARW+24,SCALARW+32,59)
        leaq    9216(tab), %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// Add the entry of block 5 and select the entry for the digit of
// block 4 (teeth at bits 202, 209, ..., 244 of w)
        combdigit7(SCALARW+24,SCALARW+32,10)
        leaq    15360(tab), %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// Add the entry of block 4 and select the entry for the digit of
// block 3 (teeth at bits 153, 160, ..., 195 of w)
        combdigit7(SCALARW+16,SCALARW+24,25)
        leaq    21504(tab), %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// Add the entry of block 3 and select the entry for the digit of
// block 2 (teeth at bits 104, 111, ..., 146 of w)
        combdigit7(SCALARW+8,SCALARW+16,40)
        leaq    27648(tab), %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// Add the entry of block 2 and select the entry for the digit of
// block 1 (teeth at bits 55, 62, ..., 97 of w)
        combdigit7(SCALARW,SCALARW+8,55)
        leaq    33792(tab), %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// Add the entry of block 1 and select the entry for the digit of
// block 0 (teeth at bits 6, 13, ..., 48 of w)
        combdigit7(SCALARW,SCALARW+8,6)
        leaq    39936(tab), %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// Add the entry of block 0, selecting nothing

        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        movq    tab, %rcx
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// Shift w left one bit for the next iteration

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

        subq    $1, iter
        jnz     Lp384_montjscalarmulbase_alt_loop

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
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        movq    tab, %rcx
        leaq    TMPACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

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

// Negate the y coordinate (y := p_384 - y) if the scalar was folded and
// y is nonzero

        movq    ACC+48(%rsp), %r8
        movq    ACC+56(%rsp), %r9
        movq    ACC+64(%rsp), %r10
        movq    ACC+72(%rsp), %r11
        movq    ACC+80(%rsp), %r12
        movq    ACC+88(%rsp), %r13
        movq    %r8, %rax
        orq     %r9, %rax
        orq     %r10, %rax
        orq     %r11, %rax
        orq     %r12, %rax
        orq     %r13, %rax
        negq    %rax
        sbbq    %rax, %rax
        andq    FOLDM(%rsp), %rax
        movq    $0x00000000ffffffff, %rbx
        movq    $0xffffffff00000000, %rcx
        movq    $0xfffffffffffffffe, %rdx
        movq    $0xffffffffffffffff, %rbp
        movq    $0xffffffffffffffff, %rsi
        movq    $0xffffffffffffffff, %rdi
        subq    %r8, %rbx
        sbbq    %r9, %rcx
        sbbq    %r10, %rdx
        sbbq    %r11, %rbp
        sbbq    %r12, %rsi
        sbbq    %r13, %rdi
        testq   %rax, %rax
        cmovnzq %rbx, %r8
        cmovnzq %rcx, %r9
        cmovnzq %rdx, %r10
        cmovnzq %rbp, %r11
        cmovnzq %rsi, %r12
        cmovnzq %rdi, %r13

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
        movq    %r8, 48(%rdi)
        movq    %r9, 56(%rdi)
        movq    %r10, 64(%rdi)
        movq    %r11, 72(%rdi)
        movq    %r12, 80(%rdi)
        movq    %r13, 88(%rdi)
        movq    ACC+96(%rsp), %rax
        movq    %rax, 96(%rdi)
        movq    ACC+104(%rsp), %rax
        movq    %rax, 104(%rdi)
        movq    ACC+112(%rsp), %rax
        movq    %rax, 112(%rdi)
        movq    ACC+120(%rsp), %rax
        movq    %rax, 120(%rdi)
        movq    ACC+128(%rsp), %rax
        movq    %rax, 128(%rdi)
        movq    ACC+136(%rsp), %rax
        movq    %rax, 136(%rdi)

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
S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmulbase_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmulbase_alt)
#endif

// ****************************************************************************
// Local point operation: the code of p384_montjdouble_alt with its field
// multiplications and squarings as calls of the local copies below, and a
// group of four entries of the scan of the 32-entry table window [%rcx] after
// each of its 8 multiplications and squarings. Arguments: %rdi = output point,
// %rsi = input point, %rdx = where to store the selected entry, %rcx = window,
// %r8 = bf (entry bf - 1 is selected, none if bf = 0), %r9 = negation flag (if
// nonzero the stored entry has y negated, p_384 - y).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmulbase_alt_p384_montjdouble)

Lp384_montjscalarmulbase_alt_p384_montjdouble:
        CFI_START
        CFI_DEC_RSP(32)
        movq    %rcx, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %rdx, 16(%rsp)
// Scan setup: %xmm6 = bf in all four dword lanes; %xmm7 = (n,n+1,n+2,n+3)
// and %xmm12 = (n+1,...,n+4) for the first entry n of the current group
// of four, both stepped by %xmm8 = (4,4,4,4); %xmm0-xmm5 accumulate the
// selected entry. Lane k of (bf > n+k) XOR (bf > n+k+1) is all ones just
// when bf = n+k+1, i.e. entry n+k is the selected one (the x86 model
// of the proofs has no SSE2 pcmpeqd); pshufd spreads it into a mask
// for the six 16-byte words of the entry.
        movd    %r8d, %xmm6
        pshufd  $0, %xmm6, %xmm6
        movq    $0x0000000100000000, %rax
        movq    %rax, %xmm7
        pshufd  $0x44, %xmm7, %xmm7
        movq    $0x0000000200000002, %rax
        movq    %rax, %xmm9
        pshufd  $0x4e, %xmm9, %xmm9
        paddd   %xmm9, %xmm7
        movl    $1, %eax
        movd    %eax, %xmm12
        pshufd  $0, %xmm12, %xmm12
        movdqa  %xmm12, %xmm8
        paddd   %xmm8, %xmm8
        paddd   %xmm8, %xmm8
        paddd   %xmm7, %xmm12
        pxor    %xmm0, %xmm0
        pxor    %xmm1, %xmm1
        pxor    %xmm2, %xmm2
        pxor    %xmm3, %xmm3
        pxor    %xmm4, %xmm4
        pxor    %xmm5, %xmm5
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(360)
        movq    %rdi, 0x150(%rsp)
        movq    %rsi, 0x158(%rsp)
// montsqr_p384(z2,z_1)
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)
        movq    0x158(%rsp), %rsi
        movq    0x150(%rsp), %rdi
// Table scan, entries 0..3
        movq    408(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  96(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
// montsqr_p384(y2,y_1)
        leaq    0x30(%rsp), %rdi
        leaq    0x30(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)
        movq    0x158(%rsp), %rsi
        movq    0x150(%rsp), %rdi
// Table scan, entries 4..7
        movq    408(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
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
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// weakadd_p384(t1,x_1,z2)
        movq    (%rsi), %rax
        addq    (%rsp), %rax
        movq    0x8(%rsi), %rcx
        adcq    0x8(%rsp), %rcx
        movq    0x10(%rsi), %r8
        adcq    0x10(%rsp), %r8
        movq    0x18(%rsi), %r9
        adcq    0x18(%rsp), %r9
        movq    0x20(%rsi), %r10
        adcq    0x20(%rsp), %r10
        movq    0x28(%rsi), %r11
        adcq    0x28(%rsp), %r11
        sbbq    %rdx, %rdx
        movl    $1, %ebx
        andq    %rdx, %rbx
        movl    $0xffffffff, %ebp
        andq    %rbp, %rdx
        xorq    %rbp, %rbp
        subq    %rdx, %rbp
        addq    %rbp, %rax
        movq    %rax, 0xf0(%rsp)
        adcq    %rdx, %rcx
        movq    %rcx, 0xf8(%rsp)
        adcq    %rbx, %r8
        movq    %r8, 0x100(%rsp)
        adcq    $0x0, %r9
        movq    %r9, 0x108(%rsp)
        adcq    $0x0, %r10
        movq    %r10, 0x110(%rsp)
        adcq    $0x0, %r11
        movq    %r11, 0x118(%rsp)
// sub_p384(t2,x_1,z2)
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
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %ebx
        andq    %rbx, %rcx
        xorq    %rbx, %rbx
        subq    %rcx, %rbx
        subq    %rbx, %rax
        movq    %rax, 0xc0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xc8(%rsp)
        sbbq    %rax, %rax
        andq    %rbx, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xd0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xd8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xe0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xe8(%rsp)
// montmul_p384(x2p,t1,t2)
        leaq    0xc0(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x158(%rsp), %rsi
        movq    0x150(%rsp), %rdi
// Table scan, entries 8..11
        movq    408(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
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
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// add_p384(t1,y_1,z_1)
        movq    0x30(%rsi), %rax
        addq    0x60(%rsi), %rax
        movq    0x38(%rsi), %rcx
        adcq    0x68(%rsi), %rcx
        movq    0x40(%rsi), %r8
        adcq    0x70(%rsi), %r8
        movq    0x48(%rsi), %r9
        adcq    0x78(%rsi), %r9
        movq    0x50(%rsi), %r10
        adcq    0x80(%rsi), %r10
        movq    0x58(%rsi), %r11
        adcq    0x88(%rsi), %r11
        movl    $0x0, %edx
        adcq    %rdx, %rdx
        movq    $0xffffffff00000001, %rbp
        addq    %rbp, %rax
        movl    $0xffffffff, %ebp
        adcq    %rbp, %rcx
        adcq    $0x1, %r8
        adcq    $0x0, %r9
        adcq    $0x0, %r10
        adcq    $0x0, %r11
        adcq    $0xffffffffffffffff, %rdx
        movl    $1, %ebx
        andq    %rdx, %rbx
        andq    %rbp, %rdx
        xorq    %rbp, %rbp
        subq    %rdx, %rbp
        subq    %rbp, %rax
        movq    %rax, 0xf0(%rsp)
        sbbq    %rdx, %rcx
        movq    %rcx, 0xf8(%rsp)
        sbbq    %rbx, %r8
        movq    %r8, 0x100(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x108(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x110(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x118(%rsp)
// montsqr_p384(x4p,x2p)
        leaq    0x120(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)
        movq    0x158(%rsp), %rsi
        movq    0x150(%rsp), %rdi
// Table scan, entries 12..15
        movq    408(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  1344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
// montmul_p384(xy2,x_1,y2)
        leaq    0x30(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    (%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x158(%rsp), %rsi
        movq    0x150(%rsp), %rdi
// Table scan, entries 16..19
        movq    408(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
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
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// montsqr_p384(t2,t1)
        leaq    0xc0(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)
        movq    0x158(%rsp), %rsi
        movq    0x150(%rsp), %rdi
// Table scan, entries 20..23
        movq    408(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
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
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// cmsub_p384(d,12,xy2,9,x4p)
        movq    $0x00000000ffffffff, %r9
        subq    0x120(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    0x128(%rsp), %r10
        movq    $0xfffffffffffffffe, %r11
        sbbq    0x130(%rsp), %r11
        movq    $0xffffffffffffffff, %r12
        sbbq    0x138(%rsp), %r12
        movq    $0xffffffffffffffff, %r13
        sbbq    0x140(%rsp), %r13
        movq    $0xffffffffffffffff, %r14
        sbbq    0x148(%rsp), %r14
        movq    $9, %rcx
        movq    %r9, %rax
        mulq    %rcx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    %r10, %rax
        xorl    %r10d, %r10d
        mulq    %rcx
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    %r11, %rax
        xorl    %r11d, %r11d
        mulq    %rcx
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    %r12, %rax
        xorl    %r12d, %r12d
        mulq    %rcx
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    %r13, %rax
        xorl    %r13d, %r13d
        mulq    %rcx
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    %r14, %rax
        movl    $1, %r14d
        mulq    %rcx
        addq    %rax, %r13
        adcq    %rdx, %r14
        movl    $12, %ecx
        movq    0x90(%rsp), %rax
        mulq    %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %rbx, %rbx
        movq    0x98(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rbx, %rbx
        movq    0xa0(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbx, %rbx
        movq    0xa8(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbx, %rbx
        movq    0xb0(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbx, %rbx
        movq    0xb8(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    $0xffffffff00000001, %rax
        mulq    %r14
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %r14, %r10
        movq    %r14, %rax
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %edx
        negq    %rcx
        mulq    %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        adcq    $0x0, %r13
        sbbq    %rcx, %rcx
        notq    %rcx
        movl    $0xffffffff, %edx
        xorq    %rax, %rax
        andq    %rcx, %rdx
        subq    %rdx, %rax
        andq    $0x1, %rcx
        subq    %rax, %r8
        movq    %r8, 0x120(%rsp)
        sbbq    %rdx, %r9
        movq    %r9, 0x128(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0x130(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x138(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x140(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x148(%rsp)
// sub_p384(t1,t2,z2)
        movq    0xc0(%rsp), %rax
        subq    (%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0x8(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0x20(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0x28(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %ebx
        andq    %rbx, %rcx
        xorq    %rbx, %rbx
        subq    %rcx, %rbx
        subq    %rbx, %rax
        movq    %rax, 0xf0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xf8(%rsp)
        sbbq    %rax, %rax
        andq    %rbx, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x100(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x108(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x110(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x118(%rsp)
// montsqr_p384(y4,y2)
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)
        movq    0x158(%rsp), %rsi
        movq    0x150(%rsp), %rdi
// Table scan, entries 24..27
        movq    408(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  2400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
        movq    0x150(%rsp), %rdi
// sub_p384(z_3,t1,y2)
        movq    0xf0(%rsp), %rax
        subq    0x30(%rsp), %rax
        movq    0xf8(%rsp), %rdx
        sbbq    0x38(%rsp), %rdx
        movq    0x100(%rsp), %r8
        sbbq    0x40(%rsp), %r8
        movq    0x108(%rsp), %r9
        sbbq    0x48(%rsp), %r9
        movq    0x110(%rsp), %r10
        sbbq    0x50(%rsp), %r10
        movq    0x118(%rsp), %r11
        sbbq    0x58(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %ebx
        andq    %rbx, %rcx
        xorq    %rbx, %rbx
        subq    %rcx, %rbx
        subq    %rbx, %rax
        movq    %rax, 0x60(%rdi)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x68(%rdi)
        sbbq    %rax, %rax
        andq    %rbx, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x70(%rdi)
        sbbq    $0x0, %r9
        movq    %r9, 0x78(%rdi)
        sbbq    $0x0, %r10
        movq    %r10, 0x80(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x88(%rdi)
// montmul_p384(dx2,d,x2p)
        leaq    0x60(%rsp), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0x120(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x158(%rsp), %rsi
        movq    0x150(%rsp), %rdi
// Table scan, entries 28..31
        movq    408(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  2688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  2784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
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
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// cmsub41_p384(x_3,xy2,d)
        movq    0xb8(%rsp), %rcx
        movq    %rcx, %r13
        shrq    $62, %rcx
        movq    0xb0(%rsp), %r12
        shldq   $2, %r12, %r13
        movq    0xa8(%rsp), %r11
        shldq   $2, %r11, %r12
        movq    0xa0(%rsp), %r10
        shldq   $2, %r10, %r11
        movq    0x98(%rsp), %r9
        shldq   $2, %r9, %r10
        movq    0x90(%rsp), %r8
        shldq   $2, %r8, %r9
        shlq    $2, %r8
        addq    $1, %rcx
        subq    0x120(%rsp), %r8
        sbbq    0x128(%rsp), %r9
        sbbq    0x130(%rsp), %r10
        sbbq    0x138(%rsp), %r11
        sbbq    0x140(%rsp), %r12
        sbbq    0x148(%rsp), %r13
        sbbq    $0, %rcx
        movq    $0xffffffff00000001, %rax
        mulq    %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %rcx, %r10
        movq    %rcx, %rax
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %edx
        negq    %rcx
        mulq    %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        adcq    $0x0, %r13
        sbbq    %rcx, %rcx
        notq    %rcx
        movl    $0xffffffff, %edx
        xorq    %rax, %rax
        andq    %rcx, %rdx
        subq    %rdx, %rax
        andq    $0x1, %rcx
        subq    %rax, %r8
        movq    %r8, (%rdi)
        sbbq    %rdx, %r9
        movq    %r9, 0x8(%rdi)
        sbbq    %rcx, %r10
        movq    %r10, 0x10(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x18(%rdi)
        sbbq    $0x0, %r12
        movq    %r12, 0x20(%rdi)
        sbbq    $0x0, %r13
        movq    %r13, 0x28(%rdi)
// cmsub38_p384(y_3,dx2,y4)
        movq    $0x00000000ffffffff, %r8
        subq    0xc0(%rsp), %r8
        movq    $0xffffffff00000000, %r9
        sbbq    0xc8(%rsp), %r9
        movq    $0xfffffffffffffffe, %r10
        sbbq    0xd0(%rsp), %r10
        movq    $0xffffffffffffffff, %r11
        sbbq    0xd8(%rsp), %r11
        movq    $0xffffffffffffffff, %r12
        sbbq    0xe0(%rsp), %r12
        movq    $0xffffffffffffffff, %r13
        sbbq    0xe8(%rsp), %r13
        movq    %r13, %r14
        shrq    $61, %r14
        shldq   $3, %r12, %r13
        shldq   $3, %r11, %r12
        shldq   $3, %r10, %r11
        shldq   $3, %r9, %r10
        shldq   $3, %r8, %r9
        shlq    $3, %r8
        addq    $1, %r14
        movl    $3, %ecx
        movq    0xf0(%rsp), %rax
        mulq    %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %rbx, %rbx
        movq    0xf8(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rbx, %rbx
        movq    0x100(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbx, %rbx
        movq    0x108(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbx, %rbx
        movq    0x110(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbx, %rbx
        movq    0x118(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    $0xffffffff00000001, %rax
        mulq    %r14
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %r14, %r10
        movq    %r14, %rax
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %edx
        negq    %rcx
        mulq    %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        adcq    $0x0, %r13
        sbbq    %rcx, %rcx
        notq    %rcx
        movl    $0xffffffff, %edx
        xorq    %rax, %rax
        andq    %rcx, %rdx
        subq    %rdx, %rax
        andq    $0x1, %rcx
        subq    %rax, %r8
        movq    %r8, 0x30(%rdi)
        sbbq    %rdx, %r9
        movq    %r9, 0x38(%rdi)
        sbbq    %rcx, %r10
        movq    %r10, 0x40(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x48(%rdi)
        sbbq    $0x0, %r12
        movq    %r12, 0x50(%rdi)
        sbbq    $0x0, %r13
        movq    %r13, 0x58(%rdi)
        CFI_INC_RSP(360)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
// Store the selected entry, negating its y if required: y := p_384 - y,
// reduced as no table entry has y = 0 (%r9 = 0 if none is selected)
        movq    16(%rsp), %rsi
        movdqu  %xmm0, 0(%rsi)
        movdqu  %xmm1, 16(%rsi)
        movdqu  %xmm2, 32(%rsi)
        movdqu  %xmm3, 48(%rsi)
        movdqu  %xmm4, 64(%rsi)
        movdqu  %xmm5, 80(%rsi)
        movq    8(%rsp), %r11
        movq    $0x00000000ffffffff, %rax
        subq    48(%rsi), %rax
        movq    $0xffffffff00000000, %rcx
        sbbq    56(%rsi), %rcx
        movq    $0xfffffffffffffffe, %rdx
        sbbq    64(%rsi), %rdx
        movq    $0xffffffffffffffff, %r8
        movq    %r8, %r9
        sbbq    72(%rsi), %r8
        movq    %r9, %r10
        sbbq    80(%rsi), %r9
        sbbq    88(%rsi), %r10
        testq   %r11, %r11
        cmovzq  48(%rsi), %rax
        cmovzq  56(%rsi), %rcx
        cmovzq  64(%rsi), %rdx
        cmovzq  72(%rsi), %r8
        cmovzq  80(%rsi), %r9
        cmovzq  88(%rsi), %r10
        movq    %rax, 48(%rsi)
        movq    %rcx, 56(%rsi)
        movq    %rdx, 64(%rsi)
        movq    %r8, 72(%rsi)
        movq    %r9, 80(%rsi)
        movq    %r10, 88(%rsi)
        CFI_INC_RSP(32)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmulbase_alt_p384_montjdouble)

// ****************************************************************************
// Local point operation: the code of p384_montjmixadd_alt with its field
// multiplications and squarings as calls of the local copies below, and a
// group of four entries of the scan of the 64-entry table window [%rcx] after
// each of the first 16 of its 18 field operations. Arguments: %rdi = output
// point, %rsi = input point, %rdx = affine point to add, over which the
// selected entry is stored after its use, %rcx = window, %r8 = bf (entry
// bf - 1 is selected, none if bf = 0), %r9 = negation flag (if nonzero the
// stored entry has y negated, p_384 - y).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

Lp384_montjscalarmulbase_alt_p384_montjmixadd:
        CFI_START
        CFI_DEC_RSP(32)
        movq    %rcx, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %rdx, 16(%rsp)
// Scan setup, as in the local doubling
        movd    %r8d, %xmm6
        pshufd  $0, %xmm6, %xmm6
        movq    $0x0000000100000000, %rax
        movq    %rax, %xmm7
        pshufd  $0x44, %xmm7, %xmm7
        movq    $0x0000000200000002, %rax
        movq    %rax, %xmm9
        pshufd  $0x4e, %xmm9, %xmm9
        paddd   %xmm9, %xmm7
        movl    $1, %eax
        movd    %eax, %xmm12
        pshufd  $0, %xmm12, %xmm12
        movdqa  %xmm12, %xmm8
        paddd   %xmm8, %xmm8
        paddd   %xmm8, %xmm8
        paddd   %xmm7, %xmm12
        pxor    %xmm0, %xmm0
        pxor    %xmm1, %xmm1
        pxor    %xmm2, %xmm2
        pxor    %xmm3, %xmm3
        pxor    %xmm4, %xmm4
        pxor    %xmm5, %xmm5
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(312)
        movq    %rsi, 0x120(%rsp)
        movq    %rdx, 0x128(%rsp)
        movq    %rdi, 0x130(%rsp)
// montsqr_p384(zp2,z_1)
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 0..3
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  96(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// montmul_p384(y2a,z_1,y_2)
        leaq    0x30(%rcx), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 4..7
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  384(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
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
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  672(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movq    0x128(%rsp), %rcx
// montmul_p384(x2a,zp2,x_2)
        leaq    (%rcx), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 8..11
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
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
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  960(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// montmul_p384(y2a,zp2,y2a)
        leaq    0x30(%rsp), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 12..15
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1248(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  1344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
        movq    0x120(%rsp), %rsi
// sub_p384(xd,x2a,x_1)
        movq    0x60(%rsp), %rax
        subq    (%rsi), %rax
        movq    0x68(%rsp), %rdx
        sbbq    0x8(%rsi), %rdx
        movq    0x70(%rsp), %r8
        sbbq    0x10(%rsi), %r8
        movq    0x78(%rsp), %r9
        sbbq    0x18(%rsi), %r9
        movq    0x80(%rsp), %r10
        sbbq    0x20(%rsi), %r10
        movq    0x88(%rsp), %r11
        sbbq    0x28(%rsi), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xf0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xf8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x100(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x108(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x110(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x118(%rsp)
// Table scan, entries 16..19
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1536(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  1632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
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
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  1824(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  1904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movq    0x120(%rsp), %rsi
// sub_p384(yd,y2a,y_1)
        movq    0x30(%rsp), %rax
        subq    0x30(%rsi), %rax
        movq    0x38(%rsp), %rdx
        sbbq    0x38(%rsi), %rdx
        movq    0x40(%rsp), %r8
        sbbq    0x40(%rsi), %r8
        movq    0x48(%rsp), %r9
        sbbq    0x48(%rsi), %r9
        movq    0x50(%rsp), %r10
        sbbq    0x50(%rsi), %r10
        movq    0x58(%rsp), %r11
        sbbq    0x58(%rsi), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x30(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x38(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x40(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x48(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x50(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x58(%rsp)
// Table scan, entries 20..23
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  1920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  1936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  1952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  1968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  1984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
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
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2112(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// montsqr_p384(zz,xd)
        leaq    0x90(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 24..27
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  2400(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  2496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
// montsqr_p384(ww,yd)
        leaq    (%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 28..31
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  2688(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  2784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  2816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  2832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  2848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  2864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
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
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  2976(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  2992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movq    0x120(%rsp), %rsi
// montmul_p384(zzx1,zz,x_1)
        leaq    (%rsi), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 32..35
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  3072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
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
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  3264(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  3360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// montmul_p384(zzx2,zz,x2a)
        leaq    0x60(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 36..39
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  3552(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  3648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
// sub_p384(resx,ww,zzx1)
        movq    (%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0xe8(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, (%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x10(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rsp)
// Table scan, entries 40..43
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  3840(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  3904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  3920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  3936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  3952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  3968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  3984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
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
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  4128(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4144(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4160(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4176(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4192(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4208(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// sub_p384(t1,zzx2,zzx1)
        movq    0x60(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0x68(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x70(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x78(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x80(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x88(%rsp), %r11
        sbbq    0xe8(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x90(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x98(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xa0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xa8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xb0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xb8(%rsp)
// Table scan, entries 44..47
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  4224(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4240(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4256(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4272(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4288(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4304(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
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
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  4416(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4432(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4448(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4464(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4480(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4496(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  4512(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4528(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4544(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4560(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4576(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4592(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movq    0x120(%rsp), %rsi
// montmul_p384(resz,xd,z_1)
        leaq    0x60(%rsi), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 48..51
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  4704(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4720(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4736(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4752(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4768(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4784(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  4800(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  4816(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  4832(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  4848(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  4864(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  4880(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
// sub_p384(resx,resx,zzx2)
        movq    (%rsp), %rax
        subq    0x60(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0x68(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x70(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x78(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x80(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x88(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, (%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x10(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rsp)
// Table scan, entries 52..55
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  4992(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5008(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5024(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5040(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5056(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5072(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  5088(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5104(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5120(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5136(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5152(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5168(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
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
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  5280(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5296(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5312(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5328(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5344(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5360(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
// sub_p384(t2,zzx1,resx)
        movq    0xc0(%rsp), %rax
        subq    (%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0x8(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0x20(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0x28(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xc0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xc8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xd0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xd8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xe0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xe8(%rsp)
// Table scan, entries 56..59
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
        pshufd  $0x00, %xmm9, %xmm10
        movdqu  5376(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5392(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5408(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5424(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5440(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5456(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0x55, %xmm9, %xmm10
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
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  5568(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5584(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5600(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5616(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5632(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5648(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
        movdqu  5664(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5680(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5696(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5712(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5728(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5744(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        movq    0x120(%rsp), %rsi
// montmul_p384(t1,t1,y_1)
        leaq    0x30(%rsi), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// Table scan, entries 60..63
        movq    360(%rsp), %rax
        movdqa  %xmm6, %xmm9
        pcmpgtd %xmm7, %xmm9
        movdqa  %xmm6, %xmm10
        pcmpgtd %xmm12, %xmm10
        pxor    %xmm10, %xmm9
        paddd   %xmm8, %xmm7
        paddd   %xmm8, %xmm12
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
        pshufd  $0x55, %xmm9, %xmm10
        movdqu  5856(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5872(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5888(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  5904(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  5920(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  5936(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xaa, %xmm9, %xmm10
        movdqu  5952(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm0
        movdqu  5968(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm1
        movdqu  5984(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm2
        movdqu  6000(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm3
        movdqu  6016(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm4
        movdqu  6032(%rax), %xmm11
        pand    %xmm10, %xmm11
        pxor    %xmm11, %xmm5
        pshufd  $0xff, %xmm9, %xmm10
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
// montmul_p384(t2,yd,t2)
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
// sub_p384(resy,t2,t1)
        movq    0xc0(%rsp), %rax
        subq    0x90(%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0x98(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0xa0(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0xa8(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0xb0(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0xb8(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xc0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xc8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xd0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xd8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xe0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xe8(%rsp)
// Test if z_1 = 0, i.e. the accumulator is the point at infinity, and if
// so return (x_2, y_2, 1) with 1 in Montgomery form (2^384 - p_384),
// else the computed result
        movq    0x130(%rsp), %rdi
        movq    0x120(%rsp), %rsi
        movq    0x60(%rsi), %rax
        movq    0x68(%rsi), %rdx
        orq     0x70(%rsi), %rax
        orq     0x78(%rsi), %rdx
        orq     0x80(%rsi), %rax
        orq     0x88(%rsi), %rdx
        orq     %rdx, %rax
        movq    0x128(%rsp), %rcx
        movq    (%rcx), %rax
        movq    (%rsp), %r8
        cmovzq  %rax, %r8
        movq    0x8(%rcx), %rax
        movq    0x8(%rsp), %r9
        cmovzq  %rax, %r9
        movq    0x10(%rcx), %rax
        movq    0x10(%rsp), %r10
        cmovzq  %rax, %r10
        movq    0x18(%rcx), %rax
        movq    0x18(%rsp), %r11
        cmovzq  %rax, %r11
        movq    0x20(%rcx), %rax
        movq    0x20(%rsp), %rbx
        cmovzq  %rax, %rbx
        movq    0x28(%rcx), %rax
        movq    0x28(%rsp), %rbp
        cmovzq  %rax, %rbp
        movq    0x30(%rcx), %rax
        movq    0xc0(%rsp), %r12
        cmovzq  %rax, %r12
        movq    0x38(%rcx), %rax
        movq    0xc8(%rsp), %r13
        cmovzq  %rax, %r13
        movq    0x40(%rcx), %rax
        movq    0xd0(%rsp), %r14
        cmovzq  %rax, %r14
        movq    0x48(%rcx), %rax
        movq    0xd8(%rsp), %r15
        cmovzq  %rax, %r15
        movq    0x50(%rcx), %rax
        movq    0xe0(%rsp), %rdx
        cmovzq  %rax, %rdx
        movq    0x58(%rcx), %rax
        movq    0xe8(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %rbx, 0x20(%rdi)
        movq    %rbp, 0x28(%rdi)
        movq    %r12, 0x30(%rdi)
        movq    %r13, 0x38(%rdi)
        movq    %r14, 0x40(%rdi)
        movq    %r15, 0x48(%rdi)
        movq    %rdx, 0x50(%rdi)
        movq    %rcx, 0x58(%rdi)
        movq    0xf0(%rsp), %r8
        movq    0xf8(%rsp), %r9
        movq    0x100(%rsp), %r10
        movq    0x108(%rsp), %r11
        movq    0x110(%rsp), %rbx
        movq    0x118(%rsp), %rbp
        movq    $0xffffffff00000001, %rax
        cmovzq  %rax, %r8
        movl    $0x00000000ffffffff, %eax
        cmovzq  %rax, %r9
        movq    $1, %rax
        cmovzq  %rax, %r10
        movl    $0, %eax
        cmovzq  %rax, %r11
        cmovzq  %rax, %rbx
        cmovzq  %rax, %rbp
        movq    %r8, 0x60(%rdi)
        movq    %r9, 0x68(%rdi)
        movq    %r10, 0x70(%rdi)
        movq    %r11, 0x78(%rdi)
        movq    %rbx, 0x80(%rdi)
        movq    %rbp, 0x88(%rdi)
        CFI_INC_RSP(312)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
// Store the selected entry, negating its y if required: y := p_384 - y,
// reduced as no table entry has y = 0 (%r9 = 0 if none is selected)
        movq    16(%rsp), %rsi
        movdqu  %xmm0, 0(%rsi)
        movdqu  %xmm1, 16(%rsi)
        movdqu  %xmm2, 32(%rsi)
        movdqu  %xmm3, 48(%rsi)
        movdqu  %xmm4, 64(%rsi)
        movdqu  %xmm5, 80(%rsi)
        movq    8(%rsp), %r11
        movq    $0x00000000ffffffff, %rax
        subq    48(%rsi), %rax
        movq    $0xffffffff00000000, %rcx
        sbbq    56(%rsi), %rcx
        movq    $0xfffffffffffffffe, %rdx
        sbbq    64(%rsi), %rdx
        movq    $0xffffffffffffffff, %r8
        movq    %r8, %r9
        sbbq    72(%rsi), %r8
        movq    %r9, %r10
        sbbq    80(%rsi), %r9
        sbbq    88(%rsi), %r10
        testq   %r11, %r11
        cmovzq  48(%rsi), %rax
        cmovzq  56(%rsi), %rcx
        cmovzq  64(%rsi), %rdx
        cmovzq  72(%rsi), %r8
        cmovzq  80(%rsi), %r9
        cmovzq  88(%rsi), %r10
        movq    %rax, 48(%rsi)
        movq    %rcx, 56(%rsi)
        movq    %rdx, 64(%rsi)
        movq    %r8, 72(%rsi)
        movq    %r9, 80(%rsi)
        movq    %r10, 88(%rsi)
        CFI_INC_RSP(32)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmulbase_alt_p384_montjmixadd)

// ****************************************************************************
// Local copies of bignum_montmul_p384_alt and bignum_montsqr_p384_alt
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)

Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        movq    (%rcx), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x8(%rsi), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x10(%rsi), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x18(%rsi), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x20(%rsi), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x28(%rsi), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $32, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %rbx
        addq    %rbx, %r14
        adcq    $0, %r15
        movq    0x8(%rcx), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x20(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $32, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rbx
        addq    %rbx, %r15
        adcq    $0, %r8
        movq    0x10(%rcx), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x20(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $32, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %r14
        sbbq    $0, %r15
        sbbq    $0, %rbx
        addq    %rbx, %r8
        adcq    $0, %r9
        movq    0x18(%rcx), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x20(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $32, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0, %r15
        sbbq    $0, %r8
        sbbq    $0, %rbx
        addq    %rbx, %r9
        adcq    $0, %r10
        movq    0x20(%rcx), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x20(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $32, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0, %r8
        sbbq    $0, %r9
        sbbq    $0, %rbx
        addq    %rbx, %r10
        adcq    $0, %r11
        movq    0x28(%rcx), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x20(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $32, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %rbx
        addq    %rbx, %r11
        adcq    $0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movq    $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0x00000000ffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x0000000000000001, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0, %r12
        cmovnzq %rax, %r14
        cmovnzq %rbx, %r15
        cmovnzq %rcx, %r8
        cmovnzq %rdx, %r9
        cmovnzq %rbp, %r10
        cmovnzq %r13, %r11
        movq    %r14, (%rdi)
        movq    %r15, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmulbase_alt_bignum_montmul_p384_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)

Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    (%rsi), %rbx
        movq    0x8(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x18(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x28(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x18(%rsi), %rax
        mulq     0x20(%rsi)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x10(%rsi), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x8(%rsi), %rbx
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x20(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rcx
        movq    0x20(%rsi), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x10(%rsi), %rbx
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x20(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x18(%rsi), %rax
        mulq     0x28(%rsi)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x20(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        xorl    %r8d, %r8d
        addq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %r15, %r15
        adcq    %rcx, %rcx
        adcq    %rbx, %rbx
        adcq    %rbp, %rbp
        adcl    %r8d, %r8d
        movq    (%rsi), %rax
        mulq    %rax
        movq    %r8, (%rdi)
        movq    %rax, %r8
        movq    0x8(%rsi), %rax
        movq    %rbp, 0x8(%rdi)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x10(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x18(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x20(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x28(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x8(%rdi), %rax
        adcq    (%rdi), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rsi
        movq    %rbx, (%rdi)
        movq    %r8, %rbx
        shlq    $32, %rbx
        addq    %r8, %rbx
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        movq    %rbx, %r8
        sbbq    $0, %r8
        movq    %r9, %rbx
        shlq    $32, %rbx
        addq    %r9, %rbx
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0, %r13
        sbbq    $0, %r8
        movq    %rbx, %r9
        sbbq    $0, %r9
        movq    %r10, %rbx
        shlq    $32, %rbx
        addq    %r10, %rbx
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0, %r8
        sbbq    $0, %r9
        movq    %rbx, %r10
        sbbq    $0, %r10
        movq    %r11, %rbx
        shlq    $32, %rbx
        addq    %r11, %rbx
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        movq    %rbx, %r11
        sbbq    $0, %r11
        movq    %r12, %rbx
        shlq    $32, %rbx
        addq    %r12, %rbx
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rbx, %r12
        sbbq    $0, %r12
        movq    %r13, %rbx
        shlq    $32, %rbx
        addq    %r13, %rbx
        movq    $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movq    $0x00000000ffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0, %r11
        sbbq    $0, %r12
        movq    %rbx, %r13
        sbbq    $0, %r13
        movq    (%rdi), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rsi
        movl    $0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movq    $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0x00000000ffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x0000000000000001, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rsi, %r13
        adcq    $0, %r8
        cmovnzq %rax, %r14
        cmovnzq %r9, %r15
        cmovnzq %r10, %rcx
        cmovnzq %r11, %rbx
        cmovnzq %r12, %rbp
        cmovnzq %r13, %rsi
        movq    %r14, (%rdi)
        movq    %r15, 0x8(%rdi)
        movq    %rcx, 0x10(%rdi)
        movq    %rbx, 0x18(%rdi)
        movq    %rbp, 0x20(%rdi)
        movq    %rsi, 0x28(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmulbase_alt_bignum_montsqr_p384_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): 480 affine points 2^(49 * m) * c * G
// in Montgomery form (x * 2^384 mod p_384, then y likewise, 6 little-endian
// words each), in the order of use:
// the 32 entries of the top block m = 7, then the 64 entries of each block
// m = 6, 5, ..., 0, followed by -G (for the final correction), 46176 bytes
// in all. Entry idx of block m has c = 2^(7 * (T - 1)) +
// sum_{t < T - 1} (2 * bit t of idx - 1) * 2^(7 * t), T = 6 teeth for the top
// block and 7 for the others.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_montjscalarmulbase_alt_table), %object
.size S2N_BN_SYMBOL(p384_montjscalarmulbase_alt_table), 46176
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

        .balign 64
S2N_BN_SYMBOL(p384_montjscalarmulbase_alt_table):

// Block 7 (top): 32 entries
        .quad   0x0a503bbc2649ae37, 0x4c321ba3b72fdf11
        .quad   0x700135df2946367a, 0x1d6bf540068dc525
        .quad   0x2ba245c6b770dce6, 0x14caea7612661843
        .quad   0xd9780c2234f99953, 0x64e1e914aed9cae8
        .quad   0x4eda169285a534ab, 0xc97e26b8355d5496
        .quad   0x927e3af6ab49f7bb, 0xe1a32b62cba4dacd
        .quad   0x7c5ab19f085058ff, 0x2e3446e3084abb9d
        .quad   0x60468263dfdc199d, 0x058ec041b6d5a7ff
        .quad   0x911c6eae0e76b83c, 0xdafcc1889a7f8b9a
        .quad   0x2077865cb654a07e, 0x9db7df0e277504f9
        .quad   0xfa7360416d2dbaa9, 0x8cb33e93c436e2f8
        .quad   0xe16b16c200201100, 0x9566d341b0de72b9
        .quad   0x37722c4cfb3de1dd, 0xc23a6f637e3335af
        .quad   0x548af19652cc397e, 0x65133906cc519e06
        .quad   0x72a0607bb28e7778, 0x2553e3f6612b8fe1
        .quad   0xf40b5a3cd528b699, 0xbb769bf95390eaba
        .quad   0x035c951d31813cae, 0x9a6969733c42f73e
        .quad   0x478c0e9c4785bc31, 0x67f367bdd864639f
        .quad   0x8605e7636eec898c, 0x9620db041be7006a
        .quad   0xee0b318cba4f7f40, 0x713ad950545f0c89
        .quad   0xbe3c3ea2c11ce92f, 0xc99211a682e6abab
        .quad   0x0a9fc0a7ed6f9a18, 0xb1bcaa3c4bf85e99
        .quad   0x74fd07968f72b49d, 0xacb51e04d998964e
        .quad   0xd6d151d9a8c9e5d0, 0x55f86c63d0e94ae8
        .quad   0x0b7ad6ac13bd01f6, 0xf24f1ab21693abba
        .quad   0x850abf8d4e7b9904, 0xfa3c0c401863cac2
        .quad   0x1807e1e38bd1c0ac, 0xb5bbc58390573ad5
        .quad   0x09e4ce52c7143ba4, 0xe4002408d094b6d9
        .quad   0x9e79357143ee20ff, 0x29479b8ae238b781
        .quad   0xf0877c07a2d9f264, 0x730152fbc9c69cfc
        .quad   0x8976956a96275d24, 0xa741312684992e35
        .quad   0xef243542c335b6d0, 0x4213a49a6a7cf485
        .quad   0x50f31a25fdbf5e14, 0x5e4047bca609ab7a
        .quad   0xcb3e27a4676f505d, 0x165ac18dceac52ba
        .quad   0x0056156f1aa0a19a, 0x6376a68bbf43f70e
        .quad   0x4e5ceefebb14a806, 0x2d7cfae3e0dc4349
        .quad   0x8e570ef09d92a1ca, 0x128293d1490df91c
        .quad   0xd422f95f4a9fabe3, 0x0222809be3b34488
        .quad   0x62403eb1cf2b07d9, 0x0828929066e4a89f
        .quad   0x1fd5854905858948, 0xb2a362f0fdbe465c
        .quad   0x7551cfc1690e862a, 0x22b2fdbed4b43cdb
        .quad   0x4d60b84ab0ccef2a, 0x0572ea4f330fca83
        .quad   0x39901b4f792e36f9, 0x6f68a940b0f18819
        .quad   0xaaee3d4b83681712, 0xb8a9724ca98bec89
        .quad   0x98e86b122b647e0f, 0x790d1d7e61a2e21e
        .quad   0x8d5bb8e49cc9f43d, 0xfb16daae9577ae0b
        .quad   0x033526645395d1c0, 0x7f595918a6b84bf3
        .quad   0x74bb895d23984aed, 0x4db8d310123e6616
        .quad   0x23499fef6a5303df, 0x7426c62eee2d5c02
        .quad   0x047111c025af8680, 0xcaf07370e7e4d4b9
        .quad   0x76d38118fcb61163, 0x26178f5bb4509ed4
        .quad   0xc013de7846a9bdf8, 0x4fa1951aa6f56a2b
        .quad   0xfdbbebc9c8d96469, 0xdee18aad2a1bc264
        .quad   0x8fe7b40fbfbdec10, 0xd03db22e85614bde
        .quad   0x272ebbe1203b6e3c, 0x527c2fe5e45f0590
        .quad   0x8857c33637903429, 0x73271be022388f7f
        .quad   0x8da0f7c299bd119e, 0xcd92f69c5e190b09
        .quad   0x9b1a4199a696d821, 0xbc606b6cfb099985
        .quad   0x06da1d30209c6ee7, 0xc83d53cfc28c315e
        .quad   0x61f9794787d617c6, 0x5d5651fdfa284e50
        .quad   0x9474280b3ba0bc9f, 0x740c1639bc092be6
        .quad   0xa1f3834833f076c6, 0xf8da787e265951cc
        .quad   0x12687f14db4972e9, 0x6e441aa027bf4100
        .quad   0x9e19784697034061, 0x5428a5ff00ce6e18
        .quad   0x8e6374cdcbebd6d2, 0x066a6cfc01ab8f01
        .quad   0x52735ed14a0b1ea3, 0xd043658f50067016
        .quad   0x2d0df3c5ab58c517, 0x6640b7e2139798ee
        .quad   0x01bb2cd7990fefec, 0x70c1023e682980ef
        .quad   0x921f5d0242dae408, 0xc855b07a6bd268da
        .quad   0xbbb48de295cce3e7, 0x5d03c5d4ff9c9e84
        .quad   0xbd71a2312bf1aea6, 0xb4804f40072e24a0
        .quad   0xbd058f0e7d0c9171, 0xbe7b757ddef07789
        .quad   0xde58d3f9f24a8161, 0x6209041db890b319
        .quad   0xf384438c66a0fa4f, 0x29ed3fc8972bde46
        .quad   0x7225452bc10db3ae, 0x4335fd1858ff9421
        .quad   0x33bf1bd3f12aae75, 0x8fa09d3d2cb93a22
        .quad   0x02e57bd7af7eb83f, 0x1d6aeff77a955cd5
        .quad   0xc1cc86343d812647, 0x11b65854e9faa5ef
        .quad   0x44cb7bb37ff9fbf6, 0xf192533047622087
        .quad   0x6797f6ba3137565b, 0x94f4e6445207638c
        .quad   0x53003fec734c864f, 0x2f4926df082ff139
        .quad   0x390f87a0a30f3542, 0x13c8f793afccfbae
        .quad   0xce68508dedf71914, 0x26aeee5641811da5
        .quad   0x36d4e56443e2e5eb, 0xf4018cdc259954d5
        .quad   0x9fe906b0967367f0, 0x308f3223da3a583b
        .quad   0xe4c1269ba78905c5, 0x86052b99afdcc8fd
        .quad   0x9d65dfeb7c9043b6, 0xdaccd9725fe982de
        .quad   0x693f28a30258b95c, 0x9042cdb28920a658
        .quad   0x3413d0c5dbd1e5c6, 0xeac923f30e5867d4
        .quad   0xd9b37e330604a298, 0xb8b793d596a095bc
        .quad   0x11df89a01bd9b6db, 0x5b3fb1adea2355a0
        .quad   0x2edf0c462000aa15, 0x9a92004fbf49a2ab
        .quad   0x40cde9e3fa3820af, 0x870ccf0f5237ecd3
        .quad   0xcd226ad3d02631e2, 0xa4adb286625fa9ea
        .quad   0x52a73a797f797aca, 0x8dd0cc2ec0bf8af2
        .quad   0x15b32c97e3b8db55, 0x4c04a5fc7a026c5a
        .quad   0x131b753ff13ad97a, 0x988ee88ed41c4ecb
        .quad   0x9066afd958a274c6, 0x9638204641393cd8
        .quad   0x46687fc1b257710f, 0xe21a7fae89c50a67
        .quad   0xe75463a514769234, 0x77c302b69cd3c213
        .quad   0xc794a20dafd259d2, 0xe9705a9019920754
        .quad   0xa735b932f89b0f57, 0x7534d3ac8e69d636
        .quad   0xf921795fc09da33f, 0xcc6122d23bb10614
        .quad   0x60016d327c0b06bb, 0xd3ba26d7438ba96f
        .quad   0xcca31a81af241fa0, 0x913531a9671de7be
        .quad   0x4dcabe38a1357fdf, 0x94baf698bf745409
        .quad   0xb07fbbcbf71aa0ba, 0x447765fd997d15b5
        .quad   0x25c5895e81a64e6f, 0x1ac80d81f8bbd52d
        .quad   0x271ccce31c945bc0, 0x958a5cbe488b4cfd
        .quad   0x81e6bde56bd1486b, 0xb568875e71f0eeef
        .quad   0x2df31ef40e5f040b, 0x4297fac40ea09f0c
        .quad   0x15658fa7330c0925, 0xadd2e77e271bac1d
        .quad   0x5ac3aa6f7442132d, 0x3d0428cb5364860a
        .quad   0x2e23a1615fac3cce, 0x8f1edd0f368d746c
        .quad   0x2053af822a41b153, 0x91b229f4b7ddb128
        .quad   0x289ab1413bcbb491, 0xd70d3901f5cb08f9
        .quad   0x4a181ec43e7d93bd, 0xc429127ca986a19f
        .quad   0xb7cbaf155119ddf3, 0x768e0f4ab4d7e628
        .quad   0xe2690220f31ec6a7, 0x51a84cae485fd158
        .quad   0x383651cc5ffd11cc, 0x91eea4bcaa3f8f7a
        .quad   0x68643342577808e2, 0xa670d6b873644e01
        .quad   0x8f451db3f5a97415, 0xc92b987a6ed4638b
        .quad   0x22e42c664c409b2a, 0x10ec50e3ef45fcf4
        .quad   0x960bbd6cc3dab34f, 0x11be61de818fb3d9
        .quad   0x75f6d6829496214e, 0x8b77fc5f6b6d342c
        .quad   0x47385e716ceefb80, 0x8935b55fad2a7810
        .quad   0xb135d3ffaf1a6f83, 0x2f3c7bc588696ff0
        .quad   0x3852123ab9e85c98, 0x78ba9441658fbe19
        .quad   0xee15e316ad4ad076, 0x3c3405f41dedc7e9
        .quad   0x49c63c98f25b5c7f, 0x3fd08c263acd1fde
        .quad   0x2868fae032dc1351, 0x25a6a64db6d51e03
        .quad   0x6f5d795d7b83f207, 0xd65fbf3d3ab88488
        .quad   0xd278eba9ef8b9cb2, 0x4ec5ea8cd81cb683
        .quad   0x69279dbfc9fffce1, 0x078bf2f7a09eb253
        .quad   0xb8adc456e015adf4, 0x44be1bd610f320cc
        .quad   0x05ac8f6c92d5465a, 0x297e36dceb08977a
        .quad   0xe76ad4881f02024b, 0xd6dea8d602d37240
        .quad   0x660e7f1596d5a6be, 0xbeadf5223b3e5ff7
        .quad   0x59b02d1629736b81, 0xfd07d9d729c5f6bd
        .quad   0xbd03edaa463192c8, 0x90d0682f74790e1c
        .quad   0x55e82ef9dddc0eaa, 0x5f88b4896d51dfd3
        .quad   0x1a48db7975c61829, 0xce3860d18c44ee8c
        .quad   0x0085649913b06343, 0x7be07b3d9d04bd21
        .quad   0xeb6b360d2c65be4f, 0x0fc8a376289d9c53
        .quad   0x412fa18f22f0e284, 0x4f1e1fbf687c2020
        .quad   0x9fd135d8c3215809, 0xc3c8d248630de939
        .quad   0x6deabb7827425327, 0xa69b6b6a37fc94f5
        .quad   0x1c9c8f34f1ec674d, 0xec795d5b538bb298
        .quad   0xfcdb52647fc59d84, 0x1a28b9ea971b8759
        .quad   0x51a6b2313ec46fa8, 0x073e74cdd546a35e
        .quad   0x1e65a77f1791e910, 0xb2f2355253d7389d
        .quad   0xa10c443b56a2f110, 0x310ef0e83731fe84
        .quad   0xbea2c950e6024621, 0xe2b6167dcb0fe502
        .quad   0x45b1af7547e4a91b, 0xd1e37d5348049037
        .quad   0xd4f6de73bcaaa8c3, 0xeb7c5ca763b25e28
        .quad   0x328e91d4ed1c5c18, 0x106d9e50b6b51f87
        .quad   0x1e28c4f72272fc30, 0x9199a18eadc96620
        .quad   0xda64a46c3f7fdd78, 0xb9287b99d740aa40
        .quad   0xcd4ef6b87735c41a, 0xd709f23902b2986b
        .quad   0x4ff9f349e73c7a3b, 0x0ffc4f3577a251f6
        .quad   0x043c63dcf0d99519, 0x5f9054214cb05b5d
        .quad   0x0aa083de2f116898, 0x68d45975d31e2335
        .quad   0x76e8b8ace1254324, 0x74f78e2f04c8739a
        .quad   0xe59426384dd40f64, 0xd574148b4f45e05f
        .quad   0x50ad6c26848146e3, 0x54033be58f9c0b0e
        .quad   0x2f04941a5b9e1a0d, 0x42ea21c6796cafa3
        .quad   0x11ed3faa2862efb5, 0x31775f11243558e6
        .quad   0xce145d5cbf9c08c0, 0x33bb2b23ce97b781
        .quad   0xc5afe13e8862cc7d, 0x2d130e5994c406cf
        .quad   0xacb8f043d88ac048, 0x3b104603c44c67a2
        .quad   0xd249666be5333f1a, 0xd2d784c6c24e160a
        .quad   0xd51baf25d6ac8906, 0xe0d0281411aa980c
        .quad   0x8437c27ad3dac562, 0xa88960b8dc566506
        .quad   0x8a0c85a4c510df63, 0x0ecd36daace1c533
        .quad   0xa80f3fc7f40a7ed3, 0x7222584d9cd376b9
        .quad   0x32e11bdbcdd28026, 0x45ffde83064cf3b5
        .quad   0xdbddba183b586ca3, 0xa910665a5b7fc4a1
        .quad   0xf905406ef10692a0, 0x4de6eb7ef2e79a16
        .quad   0xa9953409f8f7b318, 0x536772bd5290c309
        .quad   0xd6209f676e30932b, 0xee1b244ef6305149
        .quad   0x8f7bd8110ea9cb05, 0x857577c1ef368976
        .quad   0x4c5db1850c6fd542, 0x051552d26ea79277
        .quad   0xf88ccaf62c6fd633, 0xa894ef0a0ab381aa
        .quad   0x95f914a6c5b86f18, 0x413e3dfc0f7df33f
        .quad   0xed967343fff9d845, 0x5542afbd234c8d80
        .quad   0xf3f4177c7c905489, 0xe753a5704b4b1064
        .quad   0xa577fd6460d11ec3, 0x3e1fa02e2c7ad96c
        .quad   0x44453468b8f68e77, 0x9a958025f82e4a13
        .quad   0xcddd012510573fd7, 0x2586c00f6f7a1275
        .quad   0xbd7733b445413cda, 0x5812a35dfed6a6a8
        .quad   0xb4186e56f3760d43, 0xf5ad3dac1436f3d8
        .quad   0x314338ca597c9598, 0x72a9b76564ab18ab

// Block 6: 64 entries
        .quad   0x6f3b7940a009bee5, 0x73a4d121cb56cc19
        .quad   0xa88b464470c76fa9, 0x4a7e85a07bdda5b8
        .quad   0xf6e861937d04d1ae, 0xee7db6ba10015e6d
        .quad   0xcb806f80ac45d67c, 0x153a8edd408ded0e
        .quad   0x0bd6e6026ad05eed, 0xca7a0f916f1919ff
        .quad   0xb1dae442feb7a1da, 0x61f796ec4423e2a1
        .quad   0x64045d847ebce1ee, 0x46f24ee8674bde30
        .quad   0xf505c5013db5aed8, 0xd61e619235a98e8e
        .quad   0xbd535ee09c9099a5, 0x55484f52807b23db
        .quad   0xe13c54a96569bf4b, 0xcafd1be52e2bbee0
        .quad   0xf5099841b4d68dd1, 0x2e8ffbf057d8ecb3
        .quad   0x48a78e961c764a91, 0x1425c2ecf5632130
        .quad   0x6df4d26a655654a9, 0x222014ac3bf08a5f
        .quad   0x19f24a34c749a062, 0x959fd61f406eed60
        .quad   0xd66341009039930d, 0xa2f6d9b7cad2504a
        .quad   0x6c9fa1664a9ab699, 0x18c2bbeab220ba13
        .quad   0x77b8611b0abb0d75, 0xc8cb692587e8a822
        .quad   0xb4521b81821d4fa5, 0xe4099acede77dcc3
        .quad   0x58f542336dabda76, 0x1a9197d2a5ec2552
        .quad   0x5155605ffa434d8d, 0xdd142e13b7ab40d3
        .quad   0xf0679f073940804f, 0x8f56ecae3b0535c9
        .quad   0x999a728879103b6f, 0x1e736a2dcec0b5d3
        .quad   0xdbda32a143460330, 0x1f8d45eda817e4c3
        .quad   0xffc3dd85a4b48be0, 0xf78fe634dae60e29
        .quad   0xa8001b10f77839c3, 0xf87c6d1218914bd6
        .quad   0xe49f42719bab2d76, 0x9beff5d22c2ef1a4
        .quad   0x5709475f3341e46a, 0xa67d625dc90cfe18
        .quad   0xeb12169cb2776384, 0xfa40c435c8686105
        .quad   0xa9a461ce67185db4, 0xfbd179aaa0e1ebef
        .quad   0xfd6eeda379ad81c7, 0x85518a0cf9d9d576
        .quad   0x74fa68324c1775e4, 0xde28fa42175688d3
        .quad   0xc1b015d17041c60f, 0x9efccd3fb8580929
        .quad   0x99281e0b171e4e4e, 0x9e63c8d1272678d7
        .quad   0xc10248fad61d1486, 0x88aa189717706618
        .quad   0x94301d6390a8dd91, 0x9aaf8b2f31a24db5
        .quad   0x00041f5accda1c7f, 0x761c82679c467578
        .quad   0xb78a3c48d0e39f3b, 0x946cf3ff486b0afc
        .quad   0x2b58eb003b4723ba, 0xfaf152994c84556b
        .quad   0xf57540ffb54abada, 0xb09f47655b180484
        .quad   0x7cfa0d8264702b70, 0x3a1bea09e63ba5fe
        .quad   0xefe1b93f1968f553, 0x7fab0c897121d50e
        .quad   0xea34c4d12e0ee4a7, 0xc18d6fb3abd90273
        .quad   0xbbe289ae60fef9e8, 0x8a1b4c5bc4a0e524
        .quad   0x130bffe25d1c91a3, 0x622acfcdcdc03e7e
        .quad   0x6484a9b082f34c6d, 0x283898e8cebe5b3c
        .quad   0x8ea72fc55beaed3b, 0xb61aeff60f172a93
        .quad   0x17fcb524264fbbec, 0xf3917eb7ecaad728
        .quad   0xf1b0f4d828a010a6, 0x0d530d9d87e4b6da
        .quad   0xba5b3f192bb2a123, 0xc33b1482971ab99f
        .quad   0x9c58fee310dc436e, 0x7033461e7ce7ffce
        .quad   0x63fb24ccb10df8d9, 0x647db33ae227b9c3
        .quad   0x00cba46020517e16, 0x1c0a6712875e80f5
        .quad   0x8eb8619b5f44f185, 0x8a82d1c33180e92d
        .quad   0xb3bd9d3f5f99c1f0, 0x52490cbfec74e017
        .quad   0xdc63ce3b497f044c, 0x0e5fd9e53e8dd7da
        .quad   0xb5144dbc28d8ef7d, 0x6bc14afa1c818a6f
        .quad   0x4e64788067e79bfb, 0xa492a24b185a8ec9
        .quad   0xcc2e12f9b3821bde, 0xe6a0149558a3695a
        .quad   0x52134d29f28b8aa1, 0xffbaf952dc0609af
        .quad   0x59f93e89ff94d767, 0xb0b5f02aeb9f12ab
        .quad   0x587d9263f38f782b, 0xb511c98dd07c5ee4
        .quad   0x4cb0f4eecb31b4a8, 0x341bda7efa7f7ab2
        .quad   0xb55fb18ee46375c9, 0xb973096e109d5e1e
        .quad   0xf7b32791d9b6908f, 0x433932a2b31adbff
        .quad   0xd205745207cf2b76, 0xeae931257b8af3c4
        .quad   0xc0e89fa3908ed15d, 0x959cc128814003f2
        .quad   0x2e2b3e6f6d0e6ccf, 0xd91b449d1448796d
        .quad   0x32428beef88fe4e6, 0x5fe11842a504df79
        .quad   0xedf80900b8972d57, 0x5202bd42a40aebdc
        .quad   0xc9ef00068bb44c37, 0x19968c718f264879
        .quad   0x93b2af0b96b14e35, 0x0ad15221d8c5b08a
        .quad   0xe063a98adc8f9741, 0x5384c86179d5e893
        .quad   0xd4f133ecde778b29, 0x9f6eb68fb146b7b0
        .quad   0x4670941448030207, 0x350aa97a3ef1d8af
        .quad   0x989ac9bb1859722a, 0xabd937c9ebe7e163
        .quad   0xba0a7df5962b6db8, 0xc388a1ad44f55d26
        .quad   0x958837136966b918, 0x3804d73ad09e5a56
        .quad   0xab65fcfc797c6ef5, 0x33fbe41676245454
        .quad   0x897bde9e8bf759b9, 0x262570854be3f4ed
        .quad   0xf61fc6cd740bafbf, 0x7d504b85b18fc748
        .quad   0x9342df0ce2ff444d, 0xd7b5fffb629384a3
        .quad   0x48391fa2fbe4f14b, 0xfc120859316d7108
        .quad   0xc865fa150a8ec7d5, 0x4928a54a12c8cef7
        .quad   0x4abf187c9b97bef5, 0x42435b47816c2a76
        .quad   0x02b4d46113a29e67, 0x423a96ab31f7dba2
        .quad   0x662d130a16ec8737, 0xce4c98b2228432f8
        .quad   0x0d6ea10414711355, 0xce867fa95dd99b00
        .quad   0x944aa8e3f29f6ebd, 0x203a83365b24118e
        .quad   0xc60bf3a13ae8e3ff, 0x718fe91d8dd25ce0
        .quad   0xe76edf93a51a0e29, 0xbfe1531df69abfce
        .quad   0x7b264baa00fac3bb, 0x211c28a0ce29beab
        .quad   0xeb85d0ee9117a6dd, 0x3f3f45dd0750a2a3
        .quad   0x460284802f8545ab, 0x3e14397f00bcc41e
        .quad   0x1e6557efdd5922b9, 0x459af9a38560965b
        .quad   0xf675e9ada9f9b91c, 0x62a905593ab5c7ef
        .quad   0xb3298e6013679499, 0x02477f41d2681825
        .quad   0xcb29f59ff7f5dd40, 0xc41c76b63f1774df
        .quad   0x36b3cc9b473aada9, 0xf38dc13676c4306d
        .quad   0x66186e502d62bf24, 0x1ae8b30033e44e2a
        .quad   0x9b6032ebda656e34, 0x568fbf36b1ad8a10
        .quad   0x045f2ab92b5c753d, 0x556641dd73188adb
        .quad   0x4a907403088a5cc7, 0x84151bc71198f519
        .quad   0xf5046a38f8bd1696, 0x2da19686f24b9ff1
        .quad   0xe2f3305d2718b282, 0xa14d767928653c6e
        .quad   0x2ea66b058178c55e, 0xaf8aecad3631fc47
        .quad   0x356ff799060a0d73, 0x49f33a8bb99f34e4
        .quad   0x4602684ae26eb981, 0xea9602b98cbe0263
        .quad   0x10ac4ab2232eac37, 0xde31e010786405af
        .quad   0x93b7a03566a534c5, 0x163485fe23741bec
        .quad   0xdb32652d92cf4a83, 0xf908ab45e2dcd562
        .quad   0xac52311e8081da85, 0xaf69a149881554ca
        .quad   0x2f2c28187f338830, 0x0ee5966b1210bca3
        .quad   0x9ee8e414dca77a45, 0xef3a8f2cba0db7b4
        .quad   0xc0365eca920341e1, 0x5048138b3cdfb5c2
        .quad   0x41aa42069cb66168, 0xbed6e6a6e4a6e276
        .quad   0x8d1dc195d11aa310, 0xf59490c8e86ad0b7
        .quad   0xa7345f3e7fb1e71b, 0x3e317764ca1d2866
        .quad   0x196b7744cd37384f, 0x46125fa3df9ce7d5
        .quad   0xa313e6396b661b34, 0x9f69dc9aa21bbbd6
        .quad   0x001678359b143e1d, 0x218722e11ddd2be1
        .quad   0x05e3d4e8f4469f60, 0x5e5122c8b3383861
        .quad   0xe6eb4a1afce53e55, 0xf8463cceb189fe31
        .quad   0x0cbfb46e590f2574, 0x5b158fc71a1a9806
        .quad   0x654f2cc880655c96, 0x88d76d7cf2182ec4
        .quad   0xfc8d403f0f6879bc, 0x35ee4b85d4d0cd8f
        .quad   0x775ebf745d754d75, 0xab9167923697dcb6
        .quad   0x8eafee9058175fbd, 0xd34546ac64c389d1
        .quad   0x567f9203dfff2dce, 0x8dddb96f2e0dd004
        .quad   0x431bd307943a8b7e, 0x0ae0c39c41888c3f
        .quad   0x86e198cf5e266566, 0xec7e7aa27f9056db
        .quad   0x35f6b203ae019e83, 0x6435d7f4ec8d4add
        .quad   0x28b1b21aaae6787a, 0xb24bcc6816aa30a3
        .quad   0x1f7cabab2913d942, 0x27d6b5377355ed03
        .quad   0x691af4cbadf98e67, 0x2b33710e52417188
        .quad   0x603a44e68855954a, 0x381b3035a1244fe7
        .quad   0x17b803630c360000, 0xaceefc9d49b7aad6
        .quad   0x71f5efc07f48a334, 0xa03076e75d81f3bb
        .quad   0x61b35a77379caf86, 0x0cae49ec5ad8a4cc
        .quad   0x9524326e476b0a09, 0x4c6e303c15765a3d
        .quad   0x95d13ce29c5cc68f, 0x11c213eb33ae30a4
        .quad   0x0125a2392464a8e9, 0x55e1002fce24124b
        .quad   0x6940d53497ffb4dd, 0x66c14286d462cf53
        .quad   0x4c6e37b3f041c987, 0x7c226ea204ed1f51
        .quad   0x6d89cf2eac4ea8e9, 0xcb8e57d1f6eb18e8
        .quad   0x5a87fb72cff1795f, 0xb48dc49c617957f6
        .quad   0x98f397ca79b820ee, 0x6c0a37e5f49dae8c
        .quad   0xff8f9763671e3b60, 0x2399db4d4651e60a
        .quad   0xdb79bac2508c9caa, 0xf515db92b62f2fd3
        .quad   0x613693de233dc804, 0xe8c55e4343091c74
        .quad   0x05d7085b137b9ab3, 0x25d4b7ccb1e4f026
        .quad   0xbc17210f44b8af6a, 0x805e4c2b3b239792
        .quad   0xb69a06a5247645d7, 0xa57c94b350249294
        .quad   0x6e6160d32e353e43, 0x33b2c954d9563558
        .quad   0x0f9059e6194c9a14, 0xc447b09f60e9e12f
        .quad   0xb7e472bcab456174, 0x954945e69a2c5554
        .quad   0x8695ddde4efcb16a, 0x122655356e3c52cb
        .quad   0xb282ffffcb3c7774, 0x1a1ae12d6b6d228f
        .quad   0xb6c992fe3548f740, 0xa2e1508247592215
        .quad   0xc8f73d26219d8f6a, 0x4df36812f114629b
        .quad   0xb5cabee7adeaebb6, 0xd47bfea1b64ec251
        .quad   0x60a0df5d7ceb225c, 0xc46f3566656366a0
        .quad   0xc2a854bf7f336301, 0x44f479fc62cba55e
        .quad   0xff1a788b85e648bb, 0x6ba7b69026882be7
        .quad   0x6eb97bece4137b5c, 0x016dc7751888d9eb
        .quad   0x4e39a8eb01214005, 0xa5608265a3501b04
        .quad   0xe2009e373129387a, 0xbaf05d88dcd5f776
        .quad   0xe0615857f6198e24, 0x8f55c6cddff02714
        .quad   0xc2df29528e2ed73a, 0x0f3800edcf760c34
        .quad   0x369d2435433078b0, 0x004852b684f1d89b
        .quad   0xe566bc6084a4fd0b, 0xa3cf5f279af2d387
        .quad   0xea2898345369a1b3, 0x39c695bc2211e11c
        .quad   0x8eca46191c1fd1e6, 0x73a32bb3c64f0f0f
        .quad   0xc6e0ddda7c6d37dc, 0x805edb8eae843750
        .quad   0x615079de6c8b8d6a, 0xe2eb5f9d156bb1b8
        .quad   0x67757f82c23a9954, 0x9f3d1da293ed90bf
        .quad   0x3ac8bdf452ba9b47, 0xafbed612b1e1b8f8
        .quad   0xc3cd379c329d5f92, 0x46d0f9b0f452ca50
        .quad   0x7fa3f2c8f9e57feb, 0x71a1662b4fbf3eec
        .quad   0x4f1b3ad7dfe2ad90, 0xd33785a035bd163a
        .quad   0xdd6db0309692fb3d, 0x3f51917ed99ceca9
        .quad   0x60bf8e9215c94c4c, 0x5c07f185767605d4
        .quad   0x23391345f8b313af, 0xdff30de90373f433
        .quad   0x52abd2f108c2b34f, 0xc25436b52c99bd12
        .quad   0xda47a631de158386, 0x9b9838d2d972cd2a
        .quad   0x50914f4a633905df, 0x26fc246955e976f3
        .quad   0xcfdc1cff2aa1a74e, 0x8342b00cd6b7bff3
        .quad   0x54da87287d642e98, 0x4aef5de01681fd8c
        .quad   0x28938e1aaec99e3d, 0x35079398265f818f
        .quad   0x7ae2cd150b2046e0, 0xd5734f115802d86d
        .quad   0xace69aaadbc45529, 0x634bc10846278441
        .quad   0x3e35439659d340b1, 0xf52d388c30e43935
        .quad   0x5c2c7231902e64b7, 0x27bb2d22c316dd2f
        .quad   0x16328909983fb3e3, 0x36c355869f6a3935
        .quad   0x1fc997ebb0c0d300, 0xed55e2111a9dbd58
        .quad   0x4969b56e80a0e473, 0x1ffc5f07894fe045
        .quad   0x3faccf4532c5e8d9, 0x59bf665be998aacc
        .quad   0x3d9566c51ba31993, 0x7f69d4ca5535fd90
        .quad   0xbce00a210859b8b8, 0x2ece8dc62c3a3480
        .quad   0xfad4eccf8bde9286, 0x830dfae8953c015e
        .quad   0x636ea0936ed56a48, 0xbc2dfaf0445c717b
        .quad   0xa3d23a783f7f26c4, 0xe49cce7a599ac26d
        .quad   0x18047c00a927ed3f, 0xef774de7e6b47170
        .quad   0x834cdd59496c9a14, 0xba077437ced3f78e
        .quad   0x42533791933b878d, 0x5c682dc59d974f13
        .quad   0x6a4c749d16e86d15, 0xde80d6c7395735b1
        .quad   0x211c807dfa2b70f6, 0x1fa7db64c5b8b4a3
        .quad   0xb687ecb76e99facb, 0x3f93c849ff89b082
        .quad   0x7fc073a8fb01f0f9, 0x81f4663a39b1148b
        .quad   0x9d80d09b9e964b5a, 0x24643247730a2fb7
        .quad   0xc595c117811df286, 0xc3cf47c116b6c2c3
        .quad   0x1504ea8cc3aad7bb, 0xc889af9b0f122db9
        .quad   0x59e28e0aebe24585, 0xd06db8a79da17f32
        .quad   0xc530502f850b00b6, 0x005688d88a5c1574
        .quad   0x94ee4f2e4d900289, 0x873ec83205e56ffd
        .quad   0x2788ed10985c4483, 0x08d62a2ea997f84d
        .quad   0xedd0868832e6b82b, 0x2a49a8964ba2b604
        .quad   0x5b63a51670b09339, 0x80e878878d22f0c0
        .quad   0x36f371ca60f45539, 0x51dd68310e4c4f36
        .quad   0x7f881cf4501d945d, 0x8155b09ab3cfb48e
        .quad   0xb5a4bba74a24633c, 0x217fae44a855c6cc
        .quad   0x88ec04037c408c07, 0x7f12ce00ee26db43
        .quad   0x150a56fc0b448681, 0x8e67fad37c40f2a6
        .quad   0xdbdf2da4cbbb8e19, 0x1794151bb0ed45cb
        .quad   0x436196cc0a158b66, 0x936e8c9acba03c8c
        .quad   0x278b80c3bf394b10, 0x5bb0a1347b987ade
        .quad   0xccfe0b4682b2f0c5, 0xea8967d2bbfaf549
        .quad   0x098d05d62d4df87e, 0xa6f0747dbdc7994b
        .quad   0xc5383fb77e8ff1fb, 0x40670f2fd33ee118
        .quad   0x1dbd96b016cf0e9b, 0x93b3e58a5d9f6be2
        .quad   0xc3e7f3d7906e46f9, 0x11eb73ba22441faa
        .quad   0x35b45c8054a17c90, 0x655e9d699f8bcfae
        .quad   0xe94e39119469943e, 0xcb84edaced3f0c56
        .quad   0xd4e8e0afdc722902, 0x23699a97c3f2663f
        .quad   0x3e2c4bc764012db1, 0x244da060c9e6a9ce
        .quad   0xe24934f01366ad44, 0x413f921420c538ae
        .quad   0x3d23ddf34379f4ab, 0xaea9bc1ff3b67457
        .quad   0xa7bc48cbfa208b14, 0xc6ce7a9a148d8b57
        .quad   0xb43a7f1d8595c7b2, 0x27c8e76df7c37cb3
        .quad   0xc7231ea131877501, 0xaacba9bf8ac09649
        .quad   0x0bb599ae34ca5ccf, 0x1ae8b0a1f818c10f
        .quad   0x6740325106caa02d, 0x424d54a32a88adc9
        .quad   0x8fd99108585fd7ec, 0x3239724fca995db0
        .quad   0xfe6dedbb5f740d3f, 0xb2a4bbd1f7812b18
        .quad   0x268babd1bd494b31, 0xe24af76a5ca9d061
        .quad   0x51e5c2883d3ab785, 0x1f46b5f0debd2e8a
        .quad   0x5fdbe5f073e297d5, 0xe685c42ffc168089
        .quad   0x8d789e5b0173d022, 0x0703b93aa7ea285e
        .quad   0xe7aa2a486efcdc0b, 0xced5b7274d854a26
        .quad   0x8950dd36db1b004c, 0x961834206d517cc0
        .quad   0xd27e8c1e4d414fb3, 0xbd9bf66353598a4c
        .quad   0x9f774a69efd17422, 0x1c1f5ff8843b14bc
        .quad   0xa3d38bbfcaad46e3, 0xb96f2771337ea9f1
        .quad   0xcb1734f17f3b53c9, 0xc51193fa3ba5e9d1
        .quad   0x5daf60576ece47ad, 0x80154a40b14677d7
        .quad   0x36f97ae8ed6ab172, 0xd8455934854cb3d0
        .quad   0xa3eac8eb095be974, 0x58b51d6b4d102c0b
        .quad   0xa2ca02732cafdb9c, 0xec98e73e33f36273
        .quad   0x3768823fcec4c7e7, 0x5ba561e49f139c0b
        .quad   0x673eaf116b6632b3, 0x672307e12c973b88
        .quad   0x9652f89a2be81d58, 0x43f1d13161150ce5
        .quad   0x03eafab3ced5a1a2, 0x530d98ee11d6ee45
        .quad   0xfe86390f5056b902, 0x74065c0b439f90b9
        .quad   0x13fc77a8386559d0, 0x751d50db234c447e
        .quad   0x115eb350539fbe09, 0x963c8415ad641251
        .quad   0x4d254ba7339a8064, 0x0e60e04dfc1fa11c
        .quad   0x621f528d3f0d72f1, 0xe8d9611ec4ad6cd5
        .quad   0x09d2f1f080fc1b81, 0xabf9cbdba590872a
        .quad   0x87afb9bc00b2b93f, 0x953b10ca637830bf
        .quad   0x31eb343ccb710ba3, 0xab428d9147df8f56
        .quad   0x4024cd39089cb83e, 0x2d58cdd311ecc54a
        .quad   0x649fc02265b1a63e, 0xf7074ad4e9279468
        .quad   0xaa46a9d2d9435f23, 0x33f318b946ea5e12
        .quad   0x4b2852df34237179, 0xd3a000aee980d125
        .quad   0x5395c9a250d4d8c6, 0x6ef320b54d171da8
        .quad   0x3ba17292b23e86e0, 0xa811d9205222c46b
        .quad   0x99d8dc853a5b6877, 0xfb7efc17d50bf004
        .quad   0x025a19fd2d96810c, 0x3abcb85b5cb6626e
        .quad   0x6b3639a76874e85a, 0x536aaee0d609f088
        .quad   0x516eab8f5b06beb6, 0xe985204e3d5ead0d
        .quad   0x89e668ed2a1828fe, 0x5fd1c83f4ae09fd3
        .quad   0xcd9c7437f6ad4775, 0x732e2a7edf6f844b
        .quad   0x897f8582c2e74e8c, 0xceeb94be24a5c1bf
        .quad   0xadb1e7031492251d, 0x083db222a43b6e42
        .quad   0x1ecdb585decb2644, 0x21752a35b8c5ebad
        .quad   0x31db874b80faaf88, 0xb522983ba9598789
        .quad   0xef8a7397abc52d9b, 0x2aba00966561f40b
        .quad   0xd8a5c8ff2c969645, 0x5bcc41b5cab69294
        .quad   0xd410b7e4d8ceafc3, 0x1c37ed757918e25f
        .quad   0x7af2ccb0a62a78bd, 0x63f37261e87a414c
        .quad   0xa4bfc0150565bd30, 0x59948fb52eaaaa09
        .quad   0x0d370bcc767c238b, 0xee4b91d0ef3b1d29
        .quad   0xe9d73649cedc3367, 0x5452dd774e326940
        .quad   0x133b316949bb5c20, 0x3bfa2f47209bafc8
        .quad   0x05c1d41d4bac6949, 0xbf40a71fa2d255e8
        .quad   0x9322d2edb34aa38d, 0x62e36cbaf001eedf
        .quad   0xf3a496b980e7fa60, 0x114e6c8ac67ee6eb
        .quad   0x398798e9437ac319, 0xf89065fe4e23f027
        .quad   0xb41d550427d44abc, 0xeafbed3055d836a8
        .quad   0x220a5193ed9a9140, 0xdad4f4f31e41a46e
        .quad   0x3591ea3239ff6242, 0x60da80d40448fd39
        .quad   0x2093d57b30e7a86f, 0xc831ade18ca2bf14
        .quad   0xa880568748e48483, 0x6eebd998f5b1a817
        .quad   0x3daaad77c9a3a7a8, 0x8819c27b3cf12563
        .quad   0xf8e16e4fbd291192, 0x4258a3f8f2e726ac
        .quad   0x236d9e6494647420, 0x03863b5318e2efe0
        .quad   0x7abd4da7e6e8a7f7, 0xbd019db64fade761
        .quad   0xab7766fa15e6d60d, 0x0f9d47ccd3dc3bd8
        .quad   0xbf65ce8e0753d89a, 0x9100619a32e701cd
        .quad   0x71dc73214496fa5a, 0xb0bc32e3ae273cad
        .quad   0xbbd6c67402344f9b, 0x262eb8c5ae9ea900
        .quad   0xd0501147b50299f1, 0x14d40cdcff4b19cb
        .quad   0xc97fe5a47be89491, 0xbcf53f8577bdd045
        .quad   0xd2ff008bcb5a5546, 0xf5b70210924c7dc0
        .quad   0x980e286a73c6f575, 0x499a0fbd8f605f17
        .quad   0x9aa3d8d5b7410ff5, 0xe4932a7af4c841a5
        .quad   0x69902a8817c17ed5, 0x535b478810a8559e
        .quad   0x381fedf2fdf04418, 0x483d1eea57a110ab
        .quad   0xb7b599a3bb6a3fb7, 0x20f11d0e05226291
        .quad   0x7693527983862771, 0x47b349594fb73d71
        .quad   0x812140635aa76ca9, 0xae061ddacad9f923
        .quad   0x4a80eb93229a7b70, 0x64b8d0784fcf51f4
        .quad   0x2f7815c2f9b43872, 0xcb7beee53bd10906
        .quad   0x0b715fa46ab59225, 0xfd1aa789dd1720d9
        .quad   0x76fe65a274bb96e2, 0x17cf5e265b4b1d7e
        .quad   0xce46445f091253ca, 0x1f7fc0f8aef13e87
        .quad   0x16375f293e675142, 0x8e56a14a2f2274ee
        .quad   0xcf7883fb4a6e0527, 0xeec0d5c5865aa179
        .quad   0xd2f11ab1d3ee2912, 0x88f75274dbcea7d4
        .quad   0x9b02c751c55dd61d, 0x642801935031abc0
        .quad   0xfa8a8ef479346307, 0x1b296e60ba0a51ac
        .quad   0xa96dacb85ac039ec, 0x9148390c52ca0c7f
        .quad   0xa0f110aa3cd61511, 0xe3937bcfdc9c449b
        .quad   0x9c653eba02c5f5d3, 0xc4dc7975d1fa45cd
        .quad   0x3eb9d349a25b8660, 0x905d16f4b87b400c
        .quad   0x0697195a8b6ac9f0, 0x43931507ed3df7fe
        .quad   0x6b8c1e8aea27472e, 0xe0f22325242f26b1
        .quad   0xb3358d095d6b52ad, 0xd5ed4cb6f4f3c8fd
        .quad   0xa29955b2636afbac, 0x162b07486ae8dd14
        .quad   0xc08bdf81ac5b60ba, 0x340c9bb9b6836f52
        .quad   0x19e4936e7de9371b, 0x8451fef94074f52b
        .quad   0xf9ec959b321ac256, 0xd3718e89f80cd473
        .quad   0x12d1768c07f29a6f, 0x10a82b32486c38f7
        .quad   0x7bfa1c462a55a32f, 0xbcaf6ff11256c314
        .quad   0xf021e1360d570f7b, 0x674475bd97d9a647
        .quad   0x715cd12bc2ac8ca7, 0x6810bb369815af08
        .quad   0x5672c8103d9fdf52, 0x36db0df2885b8386
        .quad   0xd06aed85aa590772, 0x1b31f7c03bbad368
        .quad   0x6fb0a4c029203683, 0xe1c6fab164c0a0a2
        .quad   0x87cb638cec0ec5ad, 0x89f3350f0952da9a
        .quad   0x819c86e98b862b05, 0x97d52fe36d7b7589
        .quad   0x560cfc43dfa2d079, 0xa63a454f9a3cf3fb
        .quad   0x88bc2c9563f18970, 0x8cd44ee77be4bf7f
        .quad   0xc0004bf9ad499ed6, 0xfccaf699b65f1859
        .quad   0xa3279d7daf358883, 0xebe277c45bdb2bf7
        .quad   0xec54aab25338177a, 0xbe694b7e3d59d5cc
        .quad   0xe32f18aecf5ccdf3, 0x30802a4bdc4adbf1
        .quad   0xfa35e1fc8bfb195f, 0xb33df6cc68152642
        .quad   0x997cba35db379c90, 0xf7f5eec172ca424c
        .quad   0x2efbf681c24c812a, 0x6b2b35743b0801f9
        .quad   0x754dbd150b6b491b, 0x01f63ead0d05b3f9
        .quad   0x6f613ad556fdc30e, 0xc2a319349231db76
        .quad   0xeb630e038ff566f9, 0x1f2f23ccc39e0a3f
        .quad   0xac9a5d66ef74b587, 0x5716be6c93d5cad0
        .quad   0xe414aad6153cc877, 0x381efa2b3b77f005
        .quad   0x5b881a3cdd8b1dd9, 0xb18808c7ce149380
        .quad   0xd90050671e70856d, 0x9dcee05cc9db2281
        .quad   0x24169027cad2c7c6, 0x68fd376e26e837d4
        .quad   0x971faa1679a9a4cd, 0x60a46f79a89ecd4b
        .quad   0x33906b64c05ac901, 0xefaf59b0cdbfb7a3
        .quad   0x9b8226307e12c70b, 0xf5f6c862791dd8f7
        .quad   0x0f310ba2e9150f1d, 0xfa863cb2d42e1de3
        .quad   0x467165c59e7a9eb0, 0xb9a3436d69814185
        .quad   0xdbd2883ba8b4aa90, 0xa0ca5b127190ae47
        .quad   0xf65b5d92638b9c45, 0x1c1fa71507bf5144
        .quad   0x54b23409b7cca19c, 0xa36b2a2375074c50
        .quad   0x8d5c88be437423a2, 0x7c97135eb1aad3b5
        .quad   0xc8626a0e8970d193, 0x34de1a37867957d9
        .quad   0xb4efa5e3843d825b, 0x739a77d96d5079b4
        .quad   0x2e3e771ae1dcec9c, 0x4ec782fd705a5ce1
        .quad   0xcd6ac9a2c9aea050, 0x29c75c3d13023f85
        .quad   0x330c49303c8e77c8, 0xa51261ea7ef457ca
        .quad   0xf9c09d61b9b45d4c, 0x31e7715b8b50ee85
        .quad   0x9136fb047da5d68b, 0x390dbc54ca62bfab
        .quad   0xa6ccee438f60aaec, 0x84f8de0adf250f4f

// Block 5: 64 entries
        .quad   0xe3d4ea1aeefdce0c, 0x58808517cfe35ab2
        .quad   0x99772ecb59274b7c, 0xf8f649200c09217d
        .quad   0xe5d5891e982c883f, 0xd3d9969d0cf0cb70
        .quad   0x62b486073a7eae14, 0x897f7d5b7d8d2254
        .quad   0x9a8bcfe2f3292b12, 0x355b189a100c16c6
        .quad   0x7d7539bdb4ef4875, 0x68d289316b191372
        .quad   0xea89e9a7d4aeb85a, 0x0cdf1f51c327f4d3
        .quad   0x0359b7e3ba07f1a6, 0xa533601685dc9bab
        .quad   0xe07455d3c7db1ca2, 0xf32369206417039b
        .quad   0x44fac6d4c5fb8a30, 0x6408023719fe0eea
        .quad   0xc331622478bfb3f1, 0xe2aba1836d5471bf
        .quad   0xeb3bb2207dae6e61, 0x452d85fb94032dfe
        .quad   0x881dcd3a2df9c02d, 0xe12b26c281daaf5f
        .quad   0xe0ca99182ae235e2, 0x3b134cd786005b99
        .quad   0xc4ed4902621349f3, 0xe1ca80b384acbe60
        .quad   0x977753015164ab29, 0x59c43ea4119b83ea
        .quad   0x7a8d9a790e011751, 0xd91b6e58da8883d0
        .quad   0xd91aee5b9799e863, 0xa7e5367bfd5f2a6c
        .quad   0x6a9e8f90b73f388d, 0x91f679deb022b769
        .quad   0x8b3a9de6a0f53fcc, 0x5e653a9bd9ac7a84
        .quad   0x596b79dfd82b1755, 0x997fbd645ed4f4c5
        .quad   0xfb91433e4679803d, 0x29ba6ceddd9825af
        .quad   0xf12070b303eb3a13, 0x53b2269c93ed17a2
        .quad   0x49caa05d4fa29a6c, 0xdda36f00a91ece7d
        .quad   0x434c095a54a8cd21, 0xe891dddeca04019e
        .quad   0xe440a8a59963b8a6, 0x5ae65b1de8a6894d
        .quad   0x65df3962fa850c7d, 0x00826cf3bc672dd9
        .quad   0xbcae0ee51e246a0c, 0x8b27a0a358c50748
        .quad   0x508216f23274cbe1, 0x8956dded055fc5cd
        .quad   0x192b4700d1201de1, 0xe9f4a079cc529e6c
        .quad   0x59872a7d299683ac, 0x7bc073d14572ea20
        .quad   0xe1b8f7259ea0d68f, 0xb93522f0683c8228
        .quad   0x690e284775b3296e, 0xb69adb4b45d947f8
        .quad   0x10641c0aa5e33151, 0x43bd68015bf4cdab
        .quad   0xa4819071bb409712, 0x9a9cac3b919afc83
        .quad   0x7ffbd8e2d3b6081e, 0x688e8e64465108e3
        .quad   0xad01144ddddc7002, 0x8da2ac72615ef709
        .quad   0xf4f8b4c77d433a1c, 0x4473db66c66e3fe4
        .quad   0x7d96f1887f5587fe, 0xdbd0f2800be81bc7
        .quad   0x07a23392322f0dc8, 0x41d682eab5c1339c
        .quad   0xb89ee9353097d027, 0x73ad3edeb0a1ae30
        .quad   0x377ccb223f2f8a33, 0xf8e4928fb34785ee
        .quad   0x49341f634df5c10d, 0x4d44a2bf1f587168
        .quad   0xa0cb0fc67e1cc5ea, 0x132387052c7c7ab9
        .quad   0xcd0792108e58138a, 0xd5fc19f7e6f9de6d
        .quad   0x958837de66a869ea, 0x754e4774f296778e
        .quad   0xab366aa907e2cb94, 0x15217f41ef459d36
        .quad   0x16bec969ae6bb028, 0x6d2e3b88168fc7df
        .quad   0x523109fddf068ab5, 0x3e1b8602276f1150
        .quad   0xca42cb12fe69b589, 0x738f59ca35f1ea5a
        .quad   0x047e04d798bd14a0, 0x9223352bd85aadf7
        .quad   0xeaccce6cc0898b92, 0x21f1cc1083edd85f
        .quad   0xe624b80c91c27a93, 0x80a998c151ee7e9b
        .quad   0x315a16986524f946, 0xf8b7344f75d097cf
        .quad   0x51a5eebdd152dca0, 0xc67762ed53d2cbb0
        .quad   0xac7a908cacc458c0, 0xb6d8dfe90817d268
        .quad   0x315f6256e0cd39b6, 0x393e7f0752fa75f6
        .quad   0x178a1508a591bd0d, 0xf2d5362e37e978ac
        .quad   0x50cbb283e0ecf8d9, 0x2faed7a63449a381
        .quad   0x2a7579eff1736d0b, 0x7d86b6a47805d254
        .quad   0x988858b2196863fc, 0xb783d3fcbd0d47a2
        .quad   0xdc03e40a56022d62, 0x1d5514b10ed47b1c
        .quad   0x23a134cc6479fa69, 0xde327f6103fdfde3
        .quad   0x7083e150aa7e6c18, 0xbabac9ba17d95c16
        .quad   0x55258a537b66a7f4, 0x2e196d9a8d25f790
        .quad   0x98526c513f459fb7, 0x2c687d61788e5df7
        .quad   0x76d92a5e5f70537a, 0x48d89f57aaa03cea
        .quad   0xf75baf616492a17c, 0xda39f4011ef9157f
        .quad   0x12d7dbbef991b707, 0x16a006147b184368
        .quad   0x36d1dac60cff721b, 0x6a9d349e6e35bfa7
        .quad   0x95c9eb4227796b80, 0xb08d8608742ac29c
        .quad   0xad136aad6624343f, 0x70e833a5a8137364
        .quad   0xdec33a6a6cca1171, 0xfeb56dcbbc8738cf
        .quad   0x3a517e8415720cc8, 0x9521f4044eb5eed1
        .quad   0xb368518fc76f5c5c, 0xa41f9b41b1cdf325
        .quad   0x5e011d3f0b70c750, 0xf82653e56ceceb30
        .quad   0x0ec3adf87af018d3, 0x3d0f78a423c5b75b
        .quad   0xa4fda7f63f6e4cb8, 0xc255e225f2cf668d
        .quad   0x7483df084c1ad299, 0xce25aaa72cb76c6f
        .quad   0x37fc635114c42247, 0x0b39edcdd52bfbe8
        .quad   0x75a64e103e482f3c, 0x1aa4e645cbfa371d
        .quad   0x96768c3938de1807, 0x746e6e7655080d63
        .quad   0x855a73b51877b233, 0x848c49ee81b3dccb
        .quad   0x5acc525788eefffa, 0xd8f6271bad99a73f
        .quad   0xb65be50ea57a9a1e, 0xe0950e91a0570fa1
        .quad   0x31619b93dbe499d9, 0x86b2b13e83c0a3a4
        .quad   0xe83a81ec74e85ae4, 0x9fbc62f07b0a774f
        .quad   0x50461d437d28cd0c, 0x71653a2553fe913c
        .quad   0xd0cebb43cc5f9f97, 0xfc6d17685cf5ae4b
        .quad   0x84a8c0d7ac6ce33c, 0x5eba336cb657351d
        .quad   0xecf696771596ba02, 0x5785fc2d5805b84d
        .quad   0x0d1dbe4d53c4e0d0, 0x95a5d0c604044791
        .quad   0xbc23956488fec24d, 0x70bcad86c28be388
        .quad   0x3fbf47b7c5f0d60a, 0x4453a0bea20a679c
        .quad   0x74eff41faee5caec, 0xca8056d37d8e8e34
        .quad   0x61edc10bfb7fc0a7, 0xfb7732f69070ee7d
        .quad   0x4bcbf5460f536300, 0xba0513a7751e3655
        .quad   0xa696b4d98995f992, 0xecfe7cf15391ecc0
        .quad   0x1afb57a02713fd50, 0xf51478f2a2e4e572
        .quad   0x7180c9be54717dc3, 0xcbf7e6b159bef6ed
        .quad   0x8ed805ae6bda0431, 0x66563775321e0fc3
        .quad   0x812307f16d03e15d, 0x2387b207afc7ac03
        .quad   0x45d31b5e2f92f5b9, 0xa93a16bcfeb3a6fe
        .quad   0x2afe300e4438b2b9, 0x9ade98f3a95f24ba
        .quad   0xa61884d6fa934d0d, 0xe2d1e91d0a9d9dd6
        .quad   0xacbfb6b3e0334a11, 0xebb840a90c52d926
        .quad   0x6497179b7ba35e8e, 0x31905e6084765054
        .quad   0x8c00282d0450a1f1, 0xd5c6063724752022
        .quad   0xd2f7d75bb277d03e, 0x29483fe850721e2b
        .quad   0xe019884bd84d7cff, 0xf8acf4fa4da9b151
        .quad   0xb049754d13f6e40d, 0x794fb1a4edb9ef9b
        .quad   0xf69ee5f77f433762, 0x0f398b3024e1c571
        .quad   0xaaa1d5605f888447, 0x1797f7db20b68bd1
        .quad   0x70d053c7b30228b0, 0xd9fcfadbfaaf166f
        .quad   0xf594e24310cc91c7, 0x1ba51241e7fb27bd
        .quad   0x1bb4393efa40cd8a, 0xb74b227484968ced
        .quad   0xe323138678ba5416, 0x2985872836316f91
        .quad   0x9d2b1936d79511c4, 0xeb4d2feca1ab2cad
        .quad   0xdc67b2ad9dadb23a, 0x13e9b9609fc8fcca
        .quad   0xc6ac49c1857984e0, 0x45fd9ddf0e0ead3a
        .quad   0xf9432267d2795391, 0xe583ac14459cbb37
        .quad   0x4308456713111537, 0x66d5471244f175a9
        .quad   0xa82f8ce1f259abec, 0x5185453a0ff28ac1
        .quad   0xf48bbb82076205c9, 0x6043415a879b7a9b
        .quad   0xa327676dabaf032a, 0xb0ca23d1414cde34
        .quad   0xd37786dcc4bfa137, 0x6c10f0e4a754cc18
        .quad   0xd840f2556ddedef6, 0x574e7af2a6ee6966
        .quad   0x24314f9c3e6bffc5, 0xc59804cae2371bdb
        .quad   0x42682d67f64389d3, 0x2bfb02e1d203f0e6
        .quad   0xe2194a3979ff55e3, 0x7a7a9231e482e946
        .quad   0x7dc896c6023e6c18, 0x7da5851e224c6e52
        .quad   0x98bd1046c1d9987b, 0x8d957267ecca3d8a
        .quad   0x71fa207da75c95be, 0x5130f84a87e6cfc7
        .quad   0xa5dd48630bd24c3c, 0xf1d6b1432b021356
        .quad   0x11396e4bce5e7490, 0x15dbbfd363542ad7
        .quad   0x08449253d6932c3f, 0xd1538927c0bc4c0c
        .quad   0x47d0c6d890f07b1e, 0xd8d0247f5c485895
        .quad   0xb94f6717d8b49d9a, 0x3bb8df7467b3a3a9
        .quad   0xc205a01b239715af, 0xb988ad10fdbaadb1
        .quad   0x56f1b69c4ea4e37d, 0xd154b92cb2a4db05
        .quad   0x700cba1061218250, 0xa8598684e76b339c
        .quad   0xc6bbbc3eb8dcc1aa, 0x07b9e0b8f1761e74
        .quad   0xf974a59f4ee7030a, 0xc4f225bb6e702af0
        .quad   0x81e3e41ea6621b2b, 0x11ca0593ab5bf3ed
        .quad   0xfb574bf65fda5f1a, 0xd64016a1e931c0cb
        .quad   0x564d2a4b1400a27a, 0x58fc88e1d0edc75c
        .quad   0xca9446df329867dd, 0xbb464957dd4ddf80
        .quad   0x5a4a38ed26d53927, 0x02c850d10fc23650
        .quad   0x03b6e19f077d7942, 0xa181e78ef3447592
        .quad   0x87098dd848753b1e, 0xb29634f993e0025a
        .quad   0x93169095b2f77c45, 0xddc7fbe46c232125
        .quad   0x85529c36452dfc78, 0x100922843111665f
        .quad   0x937ebb16f2ff5eaf, 0xd5af3fab7b01c8a2
        .quad   0x3b57a29cff47f239, 0x608a772814f48250
        .quad   0x6ea069eaa07162ee, 0x7fe6dd1f13d519db
        .quad   0x293796063e2bf411, 0x7c1c5d7041307c20
        .quad   0x9ba46030cbc66a5f, 0x4f4239c62e097672
        .quad   0x101786ddfd943c97, 0xbf3ed6be5dd1a4d3
        .quad   0xecaac242cb5d45d9, 0x87a7a4c047b674b5
        .quad   0xc83772fa187241c9, 0x5afe821adc2e9df2
        .quad   0x759ba93f2b541471, 0xd2b780d48eac1b15
        .quad   0x898a7a242abe4bd8, 0x56802febc6904adc
        .quad   0x1e86fe20944cc4d5, 0x0a23691e23c1fe80
        .quad   0x64b905e38375273b, 0x0b32da33951f7ecc
        .quad   0x48de8d859ceeb4f2, 0xfd1c34f5536aa6a3
        .quad   0x45211a3e5c870ece, 0x08af4cd392fd0d16
        .quad   0x48b2c3c130d5292d, 0x4b1566334779105d
        .quad   0x0b805b87ea4cfb69, 0x3fa003ed6a8ddb0f
        .quad   0x1367ebe57b0d3c5a, 0xa58b456a196c2021
        .quad   0x5e6bf439e5da8ecf, 0x2bae099ec7dccc10
        .quad   0x7ef41e40991739b1, 0x7704c58441ea96ba
        .quad   0x2521203d7bab46dc, 0x64b016d24405e040
        .quad   0x278a98870482a128, 0x9e5dcb1834cee592
        .quad   0x4f2a7bd538d2dae4, 0xc476af184b21c0de
        .quad   0xcac69b5243f8103e, 0x4357e7a50dcc7bc9
        .quad   0xbf26c4a585fa380a, 0x8f17bc3fbd6b16e4
        .quad   0x273a875265d8d41c, 0x15eb1b542b668928
        .quad   0x984b351129c0ce38, 0x7a0fc77bb8926a99
        .quad   0xb8e682267a4d903a, 0xe9b0e785e21d409a
        .quad   0x275245f7ddf1ca79, 0x95b50488098347ba
        .quad   0xd91911916ff121d9, 0xd236a74c85b921b4
        .quad   0x03802cdf4f1cd690, 0xba89cf427f7dacea
        .quad   0x8e6faafe4bed6fdf, 0xb37d88e63bc098a2
        .quad   0x3c7ee7364c5d255a, 0x15c55c105949c2a1
        .quad   0xc40c2ef0c1aacdcd, 0x031480b492d11c14
        .quad   0x827dd53c1cfd1ee5, 0xf6efd4bba5ed4edd
        .quad   0xe857591c97aeb19e, 0x54c8a371052ddc1a
        .quad   0xda8d2729d767e140, 0xd1f494746546b427
        .quad   0x3a8f6fe713d66a35, 0x491ec0adfa479913
        .quad   0x0e269131af2a5982, 0x42cb0a7f816e1709
        .quad   0x157e76dc7521a2d5, 0xb2e061ed67426760
        .quad   0xeda462448bb36142, 0x0eaf38d521cca158
        .quad   0x3d57de0b81092b8b, 0x3099fcb192019906
        .quad   0x5467b2661c4be970, 0xa3c9075d5bc1ea41
        .quad   0x76dfe8f98615b479, 0xd0cc734bcd5e3935
        .quad   0x6eb0cf381fcadbf5, 0x194a821c88f7b5b2
        .quad   0x0b6ca315587645fb, 0x2aa3da2ac7227422
        .quad   0xd7ce15a90eff59c6, 0x0e0c1ada5b291b81
        .quad   0x2375606cef033b31, 0x87f9da2a6eeef011
        .quad   0x6c551afc82b536a6, 0xa9b19227009da0ed
        .quad   0x548cb29e7a9eaef3, 0xcc0705ce3f457516
        .quad   0x1fc6547f9389b11a, 0x7d14cb29c96bb2d2
        .quad   0x7659baa632561665, 0xf4679e2dcc8e1ab0
        .quad   0x807477f036de738f, 0x43d1ee80703fabc8
        .quad   0xc266084d9db0c686, 0xaee4dd76a5d792d8
        .quad   0x2d2a66b1bfb955bd, 0x6ee21366b673eef6
        .quad   0xc384a6ec878fb2e1, 0xc06acd46da8416c5
        .quad   0x39a3015a92778a88, 0xcc31b8434cd78b7d
        .quad   0xf3eee2e2dc8fe7c1, 0x186a723d3a383cea
        .quad   0x38a39e743350f148, 0x5423dda8705c0263
        .quad   0xaf5fdfc52f30a38d, 0xd029aaa659a9cc8a
        .quad   0xbc88cac8335d770b, 0x3504a40ca2e22c37
        .quad   0xc611a115be8e3d50, 0x690299b0f80f0d60
        .quad   0xc6510b434db08f24, 0xf474824b43fbf4d3
        .quad   0xdba7342dd5d08023, 0x4df07a97ce4c33ad
        .quad   0x34d36db337678532, 0xc00668194af5ac64
        .quad   0xdf62a9546eec7972, 0x79f60291d409275b
        .quad   0x1a1b2417f83edb16, 0xef29e3d19120fb06
        .quad   0x672e293c682cbf46, 0xb63d9601a433a96e
        .quad   0x4c2324c6c850cd0d, 0x7debd2773c752d34
        .quad   0xa7d1394c7fcd2ee8, 0xa5adfea3ece88fcd
        .quad   0xed7535fb6599ef17, 0x88676b7f27da378b
        .quad   0xd69b010e75f561e3, 0x0ef1889742374f89
        .quad   0x511f92b08fad94da, 0x134917cfbde2eb50
        .quad   0x1c8bd6fcdc01fb33, 0xc02f71f5427e233c
        .quad   0x8be0a5a35ac1ef47, 0xadda1a2a4cd9cc46
        .quad   0x7449d5fec243e638, 0x4a3ee37b8b5081a8
        .quad   0x277b8468b92cd306, 0x9aca089be4a94ad1
        .quad   0x9d20d4e0facbbb83, 0xb804c2e7e4213023
        .quad   0x741f5a53c32e9ed4, 0x4ca1cca2f839623e
        .quad   0x007c3495c7fcd651, 0x8c77f74b3745b921
        .quad   0x0202f51af01f41c2, 0x054df181ebb13762
        .quad   0xd5b0837e532a81f8, 0x27bb047d93cddb2c
        .quad   0x15e5910365a5492c, 0x1a7e1a7c257e07c6
        .quad   0xd7aef66097dbec15, 0x85b4557c1eeca2fc
        .quad   0x1f44267ec1afe3bc, 0x9639b45e2015f3e3
        .quad   0x8c22331d7ad08869, 0xce28618914c4bc6e
        .quad   0xd678fa1585994c99, 0xe00b00bc017853d5
        .quad   0x99f4680a54ddc30b, 0xcfb4ecb6507275b2
        .quad   0x58b94ea962766ba0, 0xe02787c6df03488b
        .quad   0xd5ab9f140e3ad0c1, 0x86d63364fc2f2176
        .quad   0xd9607a2f804443a0, 0x3ac4186829341489
        .quad   0xd959ff0aa95dbd73, 0x9808151f7f735021
        .quad   0x1e26dde89e2cd3cc, 0x83257ed8dcb0d635
        .quad   0x0d83227e51d65190, 0x2e79d136b59ad03a
        .quad   0x3d1d1dd2ffbbb0ad, 0x6f955dbbdf97d1ae
        .quad   0x6b98f738e7bb04b8, 0xcddb65fce1bbe5a4
        .quad   0x9d604ae859e73921, 0xc147212b0d10b98b
        .quad   0xfd69053c95f05f08, 0x464d78c83070845f
        .quad   0x06c7ddb75340030e, 0x1098c3e8a5a197cd
        .quad   0xfec72db96657d047, 0xca9779f967d9e8bb
        .quad   0xa5e3d94ae57bfe59, 0xa998c848ef3660da
        .quad   0xd5b330f2c0938e2e, 0x21c6be0beb1769e4
        .quad   0x68ea28d5fa0c897b, 0x9673b6ecf6d542d5
        .quad   0xc9326899482d3b24, 0x062c5f3c6af8d39b
        .quad   0x67502b759e0caa87, 0x707e9e63f0e2f09f
        .quad   0xc42df00f30788697, 0xe594e1bf72ff799d
        .quad   0xdfe28dd3cf9eddbc, 0xa2bd80a1aaba766c
        .quad   0xa54a35b23ecbafa2, 0x04a805d442a9cbb2
        .quad   0x7ef06485fe1a0301, 0xcbdb4c2cf472782b
        .quad   0x6a5d700b460aa28c, 0x63a212deb11006b2
        .quad   0x5ddd9d4784325ce4, 0xbf77439625d70115
        .quad   0x66a4dfa13aea6dd1, 0x478a0300d15336fd
        .quad   0xd1f39804f0bf05fa, 0xa34c2f9b0cf01c59
        .quad   0xb69cbf563a3eb6af, 0x69398e26229abe60
        .quad   0x667c207a18ded09f, 0xb39ee3ae0fcb365b
        .quad   0xa4e8cd33cfd65ee2, 0x9107d7e14ef500d0
        .quad   0x2be84bc36001eeac, 0xdb6972c5daa3d1d6
        .quad   0x6f13f39181a3a915, 0x319e9debf4a94891
        .quad   0xa580b6d1f4b5376b, 0xba2e7def9f729edb
        .quad   0xba15edde2a25ec43, 0xe5d5c1b220012c0e
        .quad   0x1295bfad0085690b, 0x6ddeda5162e0aa21
        .quad   0x44cf4ce51e6175a2, 0x815476de01639919
        .quad   0x712f499109c17120, 0x234dd56e0c31fd3d
        .quad   0x7ade94e369b3588a, 0x1156037e4a0c84ba
        .quad   0xd115e87ed1b2feef, 0x80b8cd63b6c748c6
        .quad   0x39b09b16de2558b7, 0xebf2e9aeb28c8c86
        .quad   0x43a2dd6d62062449, 0x4ddff7fd94616db4
        .quad   0xb1474f6732aef919, 0x594db9988ef9a562
        .quad   0xe09a398613d76089, 0xcdb2483c077e1b38
        .quad   0xee41f00c5ca9b2fa, 0xca76aefb96940f5e
        .quad   0x4f0a86d044b8ca76, 0xe36194b6ab5bcb13
        .quad   0x72613a7ecffe506a, 0x06eddf8ab0638d67
        .quad   0x7e14f55725264030, 0x47c24925e1cd209a
        .quad   0xe87fa0dd0a0b7c9f, 0x625bbb22f3e8109d
        .quad   0x9086c641ce6b299a, 0x476814142f7d7db0
        .quad   0xdce1b0ab83c543bc, 0x78355e9dc757e053
        .quad   0x25f0b22b73c49820, 0x2735e2efbd5d9cd5
        .quad   0x668acb4e1981865b, 0xb07932e00647087c
        .quad   0x7602c803ed1ba328, 0xda8ae874c6ad5439
        .quad   0x25c6d71a26172d2b, 0xd253d4fc1c09fe7f
        .quad   0x28b711a4aba5e513, 0xcbba40229574b176
        .quad   0x27347ad5e47277c8, 0x4be795cef1595d18
        .quad   0x0217972225dc160c, 0x648b93e14b0d88be
        .quad   0xb20374153cb1d9b4, 0x27209dc86dc202b0
        .quad   0x5361a4c005302979, 0x1df79f8e5691bfd5
        .quad   0xc405187dd7186990, 0xf0ce7c4590336855
        .quad   0xd435678ca435b174, 0xc6f6aa03fec0e143
        .quad   0x1961cc8db7fa88a7, 0xdef0b0bba4e6de38
        .quad   0x04febeb6e9d9792b, 0x19de8343304d7293
        .quad   0x4c9e6c6d8c16155e, 0x91585157ab2e6714
        .quad   0x02d21840f8be2257, 0x258893ce81877267
        .quad   0xfe6cce2e0d46f2c0, 0xdb34e69679b7c34c
        .quad   0x5f95e19cbf80c4ce, 0xe79cff657b6c416f
        .quad   0x7735c6a40cee21c4, 0x4766c32f15f726d0
        .quad   0xa241d9ae35692df1, 0x641467f6eb9ede7e
        .quad   0xcfe66199b1a5cabb, 0x2598d5415cccf25e
        .quad   0x76eedbe0f2c3109b, 0x3c08645be4e9fe68
        .quad   0x6f62611d6e3d4e6e, 0xca41b60091dcf031
        .quad   0x7cd6290a57a1af3d, 0xee4b4c684218c4a5
        .quad   0xd1b99f40b0367e61, 0x324dc5f1cdf74d01
        .quad   0x122229fdf3ecfcee, 0x062254a3a6b018db
        .quad   0xb31f48bcf8084ea5, 0x5cc6f2ba01a17517
        .quad   0x435e458d3219180c, 0x5a02d1a9f6c5c184
        .quad   0x0547c44e6f8a2a6f, 0x9f7f903809187103
        .quad   0x1a41db1c3208cd6f, 0xb95fad80b414d744
        .quad   0x742c9ed6b37a8349, 0x3f98850a0fa51c74
        .quad   0x99d8bfc2172af67e, 0x9d87ee086391ff81
        .quad   0xc9bd1698f02bfab4, 0xd0fdc5c44c25f8d3
        .quad   0x1b0408c907a115a0, 0x434832c6a9240316
        .quad   0x8ccbd637441fe2c8, 0x98c03b55cb8dce37
        .quad   0xdaf8096364dadb90, 0x13a8438d36e86cca
        .quad   0x130e90964b5504c4, 0x01b2cc9237e1f39f
        .quad   0x82a1f52461c71a7d, 0x00e5415950d310eb
        .quad   0x8d183ea770e77fad, 0xd7a7c05c7400b2b1
        .quad   0x025c0128e678bc7a, 0x4e378959503aa924
        .quad   0x71c07871069d5a44, 0x98a7103b553a79b3
        .quad   0x2e498caeeebb0361, 0x33220d3ca68cff46
        .quad   0x5653813635449d5c, 0xd05760e1dbf5e438
        .quad   0x8c52496972b232c4, 0xc410c36186b0ccb3
        .quad   0x26e256a1b9b61fa3, 0xe35a02b663e49b02
        .quad   0xca5ee5859c6b0d5d, 0x107aa6b0b2d070f4
        .quad   0x22be25a0fc654f9b, 0xc947b3fbd168cb7e
        .quad   0xd0da1c00bf2ecc3b, 0xaadba0b948ac2723
        .quad   0x37287a62954497d2, 0x38e08cdeb91700d1
        .quad   0x034c40cbab61c0d9, 0xe82e732e71ffc6ed
        .quad   0x9e0b4cdae8810ea0, 0x50581f7a0d3415a6
        .quad   0x0bcc7966448f160f, 0x6baeffa258359ae9
        .quad   0x632545067f533ced, 0x4e198e817806496e
        .quad   0xfef984299dd4ccd8, 0x9a1a14fb085aa645
        .quad   0x64014b2d034b961b, 0xb0a636a7b8fd6d9a
        .quad   0x834bf8559c04b983, 0x14d280d373477a80
        .quad   0x34acaad07d854f53, 0xbed231426b78a73a
        .quad   0xf56b5035e2d7a6bd, 0xe9e4cceb15eb12ea
        .quad   0xa84ca32bad291cbd, 0xd47072dc7e728507
        .quad   0x569a968e98f24680, 0x3aabf52aa389823a
        .quad   0x570a1023e6360127, 0x4982dd869cd3f524
        .quad   0x02cd35a71743091b, 0xf870d0ca47af8de0
        .quad   0x1352234a8bb02abd, 0x1c480f2c51aa7ec7
        .quad   0x3709d89e5f9949a6, 0x042bcef1a01bf562
        .quad   0x2d3ac8b42abcf3d9, 0x7cf27df6ddefac81
        .quad   0xd4f4cdf8c9e2bdd2, 0x79eb590e1f662c7f
        .quad   0x7ade0b81a7405f44, 0x05bd397d49ea181b
        .quad   0xfcffce0960ac37c5, 0x90bab91d2ad20bf6
        .quad   0x61dc0a6e93ad90a2, 0xe806c1921cd2f128
        .quad   0x2beaa68c3122866d, 0xe45ae75f83328b5e
        .quad   0xfbcda42bba617ff4, 0xd753798738af5a68
        .quad   0xd6032752915f0d1c, 0x28189d65b4faca5b
        .quad   0x96108e75222e8948, 0x1dc527573f141d6f
        .quad   0x1b0327abc802a255, 0x0dd24dbbd09d072c
        .quad   0xd73498a449161ed4, 0x69e168c2580b6ef0
        .quad   0xc570c77d421e101f, 0xcea2d08358e5318a
        .quad   0x2d273ebfc15c357d, 0x7d2677cd6922b0f6
        .quad   0xc09a381890cfe379, 0x45e60fb62ddcaa58
        .quad   0xe1d3916a3670411b, 0x0b0fb5e396e67a1f
        .quad   0x9ad76a24a2378ae8, 0x398cdeb5dbb97764
        .quad   0xdf7af4f9698c231b, 0x4fe32f11632950b6
        .quad   0x19c3211b29311b6b, 0xd1382fcafa2438dc
        .quad   0xd850cf39ce134df0, 0x372d7b41532add58
        .quad   0xf5b5aa056871d662, 0x31dbb08481d669ec
        .quad   0x9cd893b31252679e, 0xadc37ebadfce49fd
        .quad   0xc37c18e234b1b226, 0x86d499b08a28e682
        .quad   0xc9cb7910344fb53a, 0xb24c7bd40f67211e
        .quad   0x8e02eff16bd66afc, 0xc386fe71daec8ddb
        .quad   0x224c76d6442b3d72, 0x26aa5a27693f92e8
        .quad   0x5b688cad01c298d6, 0xae5d5e1b98b0b3f5
        .quad   0xe0724221390a13b3, 0xaa87536ffccbfa19
        .quad   0x109334e3334767bf, 0x708327a11c92a385
        .quad   0x6b8ba6eb4dc4ba52, 0xfcacd798d41a0933
        .quad   0x1d24dd8476b179c5, 0xb930ede70b715188
        .quad   0xf4ae88f643cd7a8d, 0xfd768242193ffee1
        .quad   0xa20bd1ef22278b19, 0xe3c9b5668db5830b
        .quad   0x5c7f9d9ea946d99d, 0x2c6e4b030a943f0d
        .quad   0x3d43c8c9756ab768, 0x88449e656dd655d7

// Block 4: 64 entries
        .quad   0x0db584d929764450, 0x6c4f2d3d3fadf9ab
        .quad   0x26d7797839441ac0, 0x1be2cc3a13858be3
        .quad   0x3c1631f1963d600e, 0x94bf6f8110934e5b
        .quad   0x7ce9f32ddf40de0c, 0x0aae1467decb94f4
        .quad   0xa3adbf71bd23c84a, 0x76576c7dabce0704
        .quad   0xce0721fa2b3164ab, 0x6f8ee62129490877
        .quad   0xf3ee4716b77cfdeb, 0x5be3148a060d47d8
        .quad   0xf26c2dcbaacac0f3, 0x3ea1bb4f1d7c49dc
        .quad   0xb62b5d18c5cea82b, 0xbd444451d508f8da
        .quad   0xdf8158b8b755657a, 0x5c067b3d6b14d1e0
        .quad   0x3269c6f4ce40657c, 0xae9abcb67170465f
        .quad   0xc9181e081d2ca048, 0x6871be1bbf7697d2
        .quad   0x3105e1d6e1dccd20, 0x2adff26f2a6dcc4f
        .quad   0x082a0cd32ecbe31f, 0xe236ffd20cf107b9
        .quad   0x28dd14294b4259ad, 0x5eb8a7e2f0c856f4
        .quad   0x992a70070329d94d, 0x2f8787805a0f3b5f
        .quad   0x42da377704c83c98, 0x5349bdfe5ec67bcb
        .quad   0xc1b6c8ab003402dc, 0x760440e4395c4ef0
        .quad   0x408b6572b5879d98, 0x5e1e8966e2681f6b
        .quad   0x71800ab8be62700a, 0x5b55363e83679fc0
        .quad   0x92a0559367e14435, 0x1f1b2743cc6a8468
        .quad   0xb6f2dd4f2712b51f, 0xb9679c1f1a881b45
        .quad   0x1858b6cf17d0533d, 0xcc9401f99efd7965
        .quad   0x6459e6b12a0a73a4, 0x71f83482a657e739
        .quad   0xb390d91322bf2d45, 0x578c40cb03bf28c2
        .quad   0xf477637ef2d9aa0b, 0x4757b472e99b18b8
        .quad   0x97110222ddb6ce6a, 0xa42e82c0e6f22a46
        .quad   0x4e152769d18413da, 0x2a8592f0ba65ec5f
        .quad   0xa0eef3d2ab01d21e, 0x0029acdd9a8b3ff3
        .quad   0xf2b70f0bdab4fdf0, 0x6e97b2e69524e5ad
        .quad   0xe1ae025332efc260, 0x38e7d935e1d53038
        .quad   0x3e094cbde0d008eb, 0x431eb9befef6e326
        .quad   0xe74a0e05c19bdd88, 0xed8bee640e731e13
        .quad   0xfbeb15087bed50cf, 0xad767641a18cd86e
        .quad   0x411b60d7dfc767c3, 0xfe5bbc76093a0603
        .quad   0x9bf4625a127624c9, 0x78f76c4f03399344
        .quad   0xb903c52f195325d5, 0xe5b4c0836a0d090d
        .quad   0xbfb7a8616a149d3a, 0x4ac09347efee91d1
        .quad   0xaa3ec64bbf821feb, 0xa2fba9ddba6c5089
        .quad   0x4d24d5a500e31a78, 0x28b779f918e9eec6
        .quad   0x507b5db120906994, 0xf2ee78423e47c4f9
        .quad   0x4846a8cbf4d86722, 0x9c6e02f9296a0d5b
        .quad   0x1bc0525739e0ade3, 0xfd3b5d489f1bee3f
        .quad   0x3ca878452a2eadcd, 0xec13263c283dce33
        .quad   0x306ca97e6e355a54, 0xaf7f6d55fa77601c
        .quad   0x452df7ea35235c90, 0x97f994a806e68e9d
        .quad   0x25f83287c720088b, 0x67234920bb7adb43
        .quad   0x9a1fb387c6efb65c, 0x091417ac2322b6ee
        .quad   0xce27e4fe5c4716d7, 0x18571f0f7ca0b121
        .quad   0x398b0fd2133bd0a0, 0x4693d8f19698fa89
        .quad   0xe7836383ffa81ae8, 0x795846956c0d4341
        .quad   0x653ab2da02464335, 0xbd917e08b2facb7b
        .quad   0xcf8c5a307980e2d1, 0xeff2301f8210e51f
        .quad   0x328dc63cda2d604f, 0xa8e59ccb1e4c5b74
        .quad   0x56f35bd16b64b268, 0x6fd4087fd2028695
        .quad   0x13831f94922f284b, 0x05e2546414cd80c4
        .quad   0xf20c1e08ab3af301, 0x0d28fe5b8c4f4ccc
        .quad   0xf4a6261059b49713, 0x343838c67455b076
        .quad   0xe5b174cb46b6e6dc, 0x978467bedbe43215
        .quad   0x32b3332e4b52a717, 0x9a4f3a737dbf6acd
        .quad   0x10b18fb46ebe4a43, 0x571cd7b22f61a464
        .quad   0x8f76546b9285642b, 0xf8265fb22a026bba
        .quad   0xa3bb677dbf9a2077, 0x800421e5609f312f
        .quad   0xaf4985f2272f1cdc, 0x728bc6175143f92a
        .quad   0x088789c795653d35, 0xf98839e70b744c33
        .quad   0x5b8cf33e6d535927, 0x0aaff9545ecdd227
        .quad   0xffb8601bb93501fd, 0xddbf34314c94726f
        .quad   0x0c97af8f46e2fcb4, 0xe83b37ce9dad71ec
        .quad   0x438c2cdae3390144, 0xdad0ed35ec4aebfc
        .quad   0xdd9208fb8af90d07, 0x3b4db8ec2b08a781
        .quad   0xd76da427e04c766d, 0xd8fc6f06f0b7c5a3
        .quad   0x85a833c92a4b6e98, 0x94acc2705c0e5538
        .quad   0xa5d29f615cb292e0, 0x25ace1d93ee366bd
        .quad   0x463496fea3f77eb1, 0x53720f763565d31a
        .quad   0x165988641733885b, 0x0e82b69d4ef7ca51
        .quad   0x0588bd10695d7010, 0x151f1c7962ce474b
        .quad   0xb5424ecf18a37cb3, 0x0bc38fba60d691eb
        .quad   0x7aa004e4cb0fc03f, 0x4a19643b4875f9cb
        .quad   0x5cc11235d6fbec79, 0xcb49b180da60a201
        .quad   0x564d915fde98bce0, 0xa75b6ba7a5edb8ed
        .quad   0xd81819031ee239d7, 0x661bccca33809c2f
        .quad   0x95467a266345abb7, 0xe19bdaac2a5f4e65
        .quad   0x1d02d7e09b0d9a26, 0x699e38afa0b50937
        .quad   0xb08c2fc7f17d9272, 0xd97ee22d62f03cb3
        .quad   0x960dcc9855c6f094, 0x3701a51a15e844f6
        .quad   0x3d0df0da7632a175, 0x2b0835579b585b2d
        .quad   0xf807c1df8666c1a2, 0xaf3187cbb303ad34
        .quad   0xf334c5a2c58afea9, 0xb84eea234f9ee0e1
        .quad   0x7d0294a5ed013c2b, 0xfd24d5fc5a6ff13f
        .quad   0xbd299f5606517cee, 0x0ae89641c2f6a0fe
        .quad   0x2bca8fd9aa1c3f07, 0x18cdb6dfb8d0e43e
        .quad   0x3117678afdd50301, 0xd834bc4d6b3883e3
        .quad   0xf9600015732e9eb7, 0x7123b02c04a9b5cf
        .quad   0x1c544e05bc3a9fb5, 0x6e58809db15db82b
        .quad   0xa620a731e6d1933a, 0xeebc9dad4387b6e2
        .quad   0xc03777da84599a19, 0xcebaea94cbb757f6
        .quad   0x94145b427266fbd7, 0x87a373e71d86fdc9
        .quad   0x9cceef0309fcef72, 0xd57b9c3e7ec3cf4a
        .quad   0xc127943d3a488d8d, 0x3ace94c507e182a3
        .quad   0x1ceb9dfc687a0d3b, 0xa328ece5803c2f2c
        .quad   0xd5196eece670a829, 0x78fc7b2bda169939
        .quad   0xca59eef361290a9b, 0xaa771be7dc55acc9
        .quad   0x0ba8ed397c8e5e98, 0x62b8aaaf687b1ed8
        .quad   0x050453ae08114149, 0x8df4093ac1319e3e
        .quad   0x7c5d910ade4416d3, 0xc6143695d8061c38
        .quad   0xcc8847cb83cde691, 0xca14de273d570ef6
        .quad   0xbdf775911c080d8c, 0x11fcdc806648b829
        .quad   0x6e23186bfdee8966, 0x386722ad11b60a25
        .quad   0xc37c4ada7e92049a, 0x75e4b2c90c69ce4e
        .quad   0x7d736553ed874835, 0x4c6ed2052ff7b846
        .quad   0xd983cb305db8a455, 0x33095909e53b99ea
        .quad   0x4dd71a05ebb1fbe3, 0xa639d48734f9adda
        .quad   0x454da649f807bb7b, 0x3a20905db6e30a54
        .quad   0x69da0d916fe4d657, 0x1bc81272888f39b8
        .quad   0x7bfb2f3dd168446f, 0xdad0b08b54236e16
        .quad   0x9e5d374d2e764f88, 0x78aafcb3bdd9e8f0
        .quad   0x45161867670e3a22, 0xf0e8974bbc67a927
        .quad   0x54dd509d216750ea, 0x2b4a580567fe1161
        .quad   0xc8a3ca9258a490ee, 0x24bfb4f0d029400d
        .quad   0xf6414ff4e1a070ca, 0xdd5df23869912ef1
        .quad   0x9a449a76255148f4, 0x1ea1fb25ad34dae0
        .quad   0x59b136ccde363f91, 0x92df913374675640
        .quad   0x646ecb2d8c334b9b, 0x6d5ab78affb3214a
        .quad   0x14427ed3e359921f, 0xfe6974ccaacea227
        .quad   0x3006ddc990db9fdc, 0xf942641e24df8f41
        .quad   0xee5c65efb5a8bb19, 0x5227a15642452857
        .quad   0x3818696e3332de3a, 0xadf65f1cee3433b6
        .quad   0x4eceb920a113c790, 0xfb027190a5f64166
        .quad   0x2fa1aeac8c0aef62, 0xfc2bfb53de5c392a
        .quad   0x7ae03ebcdaff5d37, 0x03881b2f62f38a67
        .quad   0xbaed2757cfcb67f3, 0x2b7f45a93db6ce92
        .quad   0xe8f6285a3a4a71f6, 0xaaf3815d4569c537
        .quad   0x9500efe3ac1c207b, 0xeec3fd121ea72b87
        .quad   0xe228576944c287ff, 0xdf1f4c44a0552b42
        .quad   0xe0119ae19f1f7503, 0x130916240dcd7721
        .quad   0xe48270a07869c141, 0x8240754721752bb7
        .quad   0xfb6afdf5850eeaa3, 0x9661cd35c5cd984b
        .quad   0x6d6452495226107b, 0xa17aeb567a66fad8
        .quad   0xe99f0976eb11c6f3, 0x343ab225919202ac
        .quad   0x93a85aa545773179, 0xe1fd640f13898ef8
        .quad   0x49d103ace1bc839f, 0x3fd4a2ed30201675
        .quad   0x7585a21cc7463995, 0xd121d2257ecf13b1
        .quad   0x72e821de70015cd3, 0x57f3c303ce530eed
        .quad   0x85d81a184d6ba9f8, 0xe527efbe17ddfc0d
        .quad   0x5a2f5f10ca29189f, 0xf04be1d160c16784
        .quad   0xaf367008beff192a, 0x218fbb71e266db7d
        .quad   0x882c3dcedb1929a7, 0xa286d2dcc8152044
        .quad   0xba5b6103ee09c20d, 0xc8cc5d99719d0a94
        .quad   0xf27ca77023dea967, 0x112956b157d82e18
        .quad   0xebd47cf0f433ca60, 0x12ad18f798ac8da2
        .quad   0xbfe9597c39238245, 0x86e5e0bf9c3e9b1b
        .quad   0x9d1541d6cdb90d2d, 0x57103d498423d7d2
        .quad   0x693e7c52f072da2c, 0x593fa4ae0ed4cea9
        .quad   0x0751d92c7eb09a12, 0x88524127741353e0
        .quad   0xac03542b8d5de3c6, 0xdf113ffeffee0d40
        .quad   0x5ce430b8b06990a9, 0x084bcdc027c54d89
        .quad   0x0df49bec1a312792, 0x171ca821d1303272
        .quad   0x4e7434cc8470dee0, 0xe9adb25dd7122314
        .quad   0xb3c21bd4e2bedd26, 0x742e43e47b9211aa
        .quad   0xfff919fcb8fb51ab, 0xd1926efdf32dcf3c
        .quad   0xdcd8345f3817e072, 0xa2b7d4d59609c3d7
        .quad   0x9a82acda9085cd27, 0xa42c008bf3dfbd8d
        .quad   0x9f54ef722dddce21, 0xbc9c4c44e1c5bde2
        .quad   0x064eecc36e1953b9, 0x6051e74b8c22c7be
        .quad   0x64238111da02c9d6, 0x32941dfc74e6b7e5
        .quad   0x2f6ab02b328c42d6, 0xdf4d42ec094ffe02
        .quad   0x085c751be1db4ae1, 0xe08be76ae3a2d081
        .quad   0x8510c681b9a5f4b7, 0x1ce8ff2d98382e10
        .quad   0xbf9e8747c97dba7e, 0x4062e1446cb87a32
        .quad   0x9f374c12897e76fc, 0x7283d0bd58fb311e
        .quad   0xc405bec556bdf975, 0x2a94b9d76ce62994
        .quad   0x0a52aa77b80ca6a2, 0x4040bfa170b9e41c
        .quad   0x239f284b17217a95, 0x908c9d2a0a59e4c1
        .quad   0x9de894d858cfc75b, 0xd61afd8faebf316b
        .quad   0xefd3a5ad89994a51, 0x57fff84db68f1176
        .quad   0x80c67f5f40db2e82, 0xfc3a171a44e11e22
        .quad   0x6399b0dfc155f990, 0x923517e0fb2922c1
        .quad   0x33b8f54a20d646d2, 0x77497a0b55b806bb
        .quad   0x4692a272c4b9ee2b, 0x2f655d081d226ab4
        .quad   0x652db2a9fdabfb62, 0x4a324f817b48f054
        .quad   0x024af943f60eefee, 0xa9212943c9921d16
        .quad   0x9924327ded8fe7cd, 0x238f2e80d95787ed
        .quad   0x05d370b35397e95a, 0x10ed3feac2a2506e
        .quad   0xf40963c9cebcde5b, 0x24b285bf52aa0cce
        .quad   0x5334c71ba9d9dd9a, 0x671a0e2506e0922e
        .quad   0x798f9b727a903548, 0x1fe3a1a0124ff469
        .quad   0xac2c32dcf70fa362, 0x0a92b915679652f4
        .quad   0x2183e3f33cb8c394, 0xbd44eb5dabf2b883
        .quad   0x89a3edaf845f1853, 0x4b5dc9deaae132fe
        .quad   0x46d079eb219e559c, 0x1a28e4e0507cbabf
        .quad   0xff81423bb838705a, 0x4d815679d4696e77
        .quad   0xb4fe139b795d1c89, 0x0676f18d8eb03104
        .quad   0x55a0e67a184ee56f, 0x7375fd849917184a
        .quad   0x6b51a7ca1db9c3a0, 0x5283b80675768f13
        .quad   0x32f2f40f7a486079, 0xba4379050460140a
        .quad   0x37305fe146554b17, 0x110583e2cfd7162e
        .quad   0xb58d66b6158765f7, 0xb3c7412ac4302a0e
        .quad   0xe3f26ac9b975350a, 0xb45cd20b2862da0e
        .quad   0x45c6ad1fc3b469a9, 0x7cab56fee15056fe
        .quad   0xa1d738ecee601915, 0x7a76b0b44f3999cd
        .quad   0x217e5b361c05d6a7, 0x521d5953ba41d578
        .quad   0x83f87859bfb55b0c, 0x7c3126f130b24ef1
        .quad   0x51b8bd0818045abf, 0x65f12f5e5dc91e3b
        .quad   0xaa7be9e0d6fb759a, 0xd7180ce4b85d560d
        .quad   0x42416afea6aa9093, 0xd0809e9888bdc97e
        .quad   0x9afa885536a279eb, 0x40d4cfa1f5e07e80
        .quad   0xd0e307081f27b089, 0x9957edb2f99bc419
        .quad   0xccb135a9c4f669aa, 0x1c2c9672a41f8f65
        .quad   0xebc928f4373d8140, 0xdc44c78de91adad6
        .quad   0xa7b2a57e87683f98, 0xeafb5e30df7c3786
        .quad   0xee6a0ee8e6e44fe8, 0x17828ad6f738cc74
        .quad   0x6c3941000c27382a, 0x884d82f5b786e031
        .quad   0xfeaf9b6ba235225e, 0x01703e22694c284e
        .quad   0xc22c9c8618f04e87, 0xa7fa3c548e93dd71
        .quad   0x0d935dc0d9e8feff, 0x928ebd12b6061b57
        .quad   0x1b291bf8147a50fd, 0xd27070603514f12b
        .quad   0x32235530e9af7166, 0x10a4bab332c50c1b
        .quad   0x41dad390f93860e6, 0x09c9ea8173dc151e
        .quad   0x1eca1a2fad7f5ae5, 0xb468512aa5a0b815
        .quad   0xbcf61893ef146c08, 0x9e3974d47d44af7b
        .quad   0x8c1d885a382a0458, 0xb81cedeefad6ea2b
        .quad   0xfa2c1c56d3da8300, 0x0b8ee0165f8b762a
        .quad   0x8ae4b493767c883c, 0x780acc9ffd3a04e6
        .quad   0x4aa7f3d25c6451ea, 0x8f45870095d53eb1
        .quad   0xd0d16f814d9353aa, 0x4237432af1f75136
        .quad   0x535f175260b1e8e6, 0x8e6650d81a54fcf1
        .quad   0xd607113026b24829, 0x0f562b99cb6b0059
        .quad   0xee6b5706beb48064, 0x3f55f9adec671b63
        .quad   0xd838e814dd427f0c, 0x3047cf7c31992bc5
        .quad   0xd5213abb050e1f00, 0xf503d5a2c883250a
        .quad   0x153527b1e6803cc6, 0x39369feeaaef283d
        .quad   0x0a81f8a1b54f7abf, 0x90a54a4e90db5c16
        .quad   0x7b9220f724782755, 0x1b630461493a7e9e
        .quad   0x07d7b3f4b33b1b0b, 0x09a5542bb15907d3
        .quad   0x234287e824fcbda6, 0x74f0eaf9c96e2b77
        .quad   0x616a8d2f560827bd, 0x44a641a4952ce7e4
        .quad   0xe98b6d59d8caf590, 0xdbf7f425b26c78a9
        .quad   0x4e2e9b812348a6a3, 0xefe69d31747c2837
        .quad   0x5407a788e7bae261, 0xcfc10b595f047e68
        .quad   0x1a37f1e3a4433779, 0xf22a20239fcdedb6
        .quad   0x1051ab91e4b767ca, 0x7229dfdf5785bc3e
        .quad   0x4e44c280c39a70e0, 0x30c3f67708252ed6
        .quad   0xd8706b4088760515, 0x4296b8503a6674f9
        .quad   0x3fe468fd57d01f18, 0xaf6884d4396612ac
        .quad   0xfbddb77018b8b120, 0xc12458b3a4a8ee5c
        .quad   0x955b282e5723c746, 0x98bd368c2598bddc
        .quad   0x56a976a6ed1e89ca, 0xd9394d7c2bab8c36
        .quad   0x7bd94334e936ddac, 0x34eefcc28ad35734
        .quad   0x1ced3c78b28ce03e, 0x459e3bd49e0b4e0f
        .quad   0xba44263a3a3265d0, 0x4a8971eb1811c313
        .quad   0x58b383d6db6244f2, 0xdad065d3fd0a184a
        .quad   0x5a1203ffeb46a941, 0x50dcdbc28d6fa912
        .quad   0xa6baa9fbe1c004b2, 0x4b8b060f0fae1470
        .quad   0x4fd10cb5631fd035, 0xaf600ec476ea8df6
        .quad   0x3965be617ebbc5dc, 0xbe8e5f693e29b1f4
        .quad   0xef1dea9bc12cba88, 0x4fb842683768982d
        .quad   0xca1cf978318ff30d, 0x086904eb97c338c2
        .quad   0xc3655014ea18824c, 0x797d8321395453e1
        .quad   0x03cd75429c88f340, 0xa8bc8825a7dde459
        .quad   0x829d6bd90801ba9a, 0x1c37963ab268968c
        .quad   0x76437e8b6939c813, 0x76f7fc4bedf205f5
        .quad   0xe52609aa89b1d4f8, 0x9868e68b8e556fd8
        .quad   0x521161fde2e5aa22, 0xafd19dc4d7da0b1e
        .quad   0x8c14315d64fb27f4, 0x85220aff06680212
        .quad   0xdee0a2561eac36eb, 0x5ca8a6dda8849944
        .quad   0x7a7c0fe12244aad8, 0x7bd2e5af4cb804bf
        .quad   0x8f28c6c01517507a, 0x92df4029429580e2
        .quad   0xaa12082e443e1980, 0x67762f6f650d677a
        .quad   0xb41f4c57ebb78464, 0x9c4ba9e0eacc9c7c
        .quad   0xe449314a813a7cfa, 0x0a12763249e167ee
        .quad   0x64614e82b8d207b3, 0x615e7b4e9b4bf4cc
        .quad   0x9314803953f656f3, 0xfb64a502167c62ae
        .quad   0x79525070cedb6e73, 0xf4fe6b223eb611be
        .quad   0x9bb133e7f37608fa, 0x31da52f32c34c6dc
        .quad   0x6ebeeea53cafa157, 0x4b567c5d5f76ff6e
        .quad   0x0e8b581a4f8ed3de, 0xf7627a9531a40a90
        .quad   0xe1f62c79f81181c1, 0xa603e587059afa92
        .quad   0x4e4ca8be412057a4, 0x9b659579cf4052e3
        .quad   0x2a4bc862bf56988c, 0xdf24be9a306409fd
        .quad   0x5700f8abb0cce943, 0x02020d39e030d569
        .quad   0x07b8f057637683e9, 0xd7fe810356a86262
        .quad   0x7feedf1978a08c1b, 0x4cd029af05113787
        .quad   0xd5a18734fac4b30f, 0xe4e3d15c58561ae3
        .quad   0x82f9254e733f6289, 0x08eb6324a31c02d1
        .quad   0xf991ae7b303839fb, 0xb6cf031f24aed485
        .quad   0xcefbec0d39f01941, 0x51e82a9c9051aa9c
        .quad   0xb95b15cf15bd72db, 0xb85e07af931d3e4f
        .quad   0x5620ca0b3e4c3c39, 0xf79ae466bd38c567
        .quad   0xdb018e075a73c84a, 0x5ad9c1bdca5241b8
        .quad   0x22616ebdbcb49369, 0x2513b18c01dd1ced
        .quad   0xf95d86c87533259c, 0xf56b7f7ba81db428
        .quad   0xaed93fd78db96d24, 0xe98bd24575d57054
        .quad   0x3cced253b6788be9, 0x0f6f9653841fc154
        .quad   0xcbf042bbeddb60d7, 0x84425d186b37c240
        .quad   0x8a2d78c0544ba94e, 0x0dedb954395d5ff2
        .quad   0x9f213b9a658a9b88, 0x9f0ff1bbe78a05db
        .quad   0x23e31f3f82b76762, 0x17ecaadd84f8ed5a
        .quad   0x7541b58c9371a07c, 0x4e27f231f17abc8d
        .quad   0xa6252c9a6878d87c, 0x46b0ea555527bda9
        .quad   0x72a75ea9b93c11ca, 0x870852433cc439e8
        .quad   0xbd299dff02568007, 0xdf2c782f29fcba51
        .quad   0xb03de0d5c367399d, 0xeb42751902780f6d
        .quad   0xa2a36970de45cd26, 0x38d9f42954841bd4
        .quad   0x0ad9525d3674d048, 0x8b60389c31579c75
        .quad   0xab14222439787711, 0x1b898e8622164ee6
        .quad   0x719e253c644aa810, 0x3aa786b4f51fe3f1
        .quad   0x3b2e7af4ffda4fa5, 0xb64f68f9b7303b4f
        .quad   0xbbe2c8587db00e52, 0xcd8c40fd99332dd1
        .quad   0xfc5b93240f82c740, 0x4caee01be8701700
        .quad   0xfe44b84badcb04e1, 0x72cef9d57ce5abd4
        .quad   0x6e61efb9b23950c1, 0xf0894f88fcafb7ca
        .quad   0xfa22b26da0fe4eb2, 0x3fbeddd99b5e803d
        .quad   0x8475caf20b690ea3, 0x92e4aca7a143ae8a
        .quad   0x4a96053d98778276, 0xf13a5dfb486622d5
        .quad   0x69df153b390e83f3, 0x92f58cf1197453ee
        .quad   0x8d7c5e6e8aa16a4b, 0x9e810ecfacefa33d
        .quad   0x686071f0c03a24b6, 0x0cc3ef343e20a5e6
        .quad   0x24b2272328d64150, 0xb99bf8e02c0c3eb1
        .quad   0x6d163e88ad4b85b5, 0xa98013a4686f25f6
        .quad   0x536a0b40ceae2ef6, 0x382b00c94246aa96
        .quad   0x57b1988f9942de9a, 0x481c58a87124887d
        .quad   0x6cc3444f1ccf76d7, 0x44c2df7c9fb3baec
        .quad   0x40de5c24596466e0, 0xa16c313545ea036c
        .quad   0xfcaeec72b4e55140, 0x017258a766813605
        .quad   0x353d396d83253016, 0x8a06791ba0853d5f
        .quad   0x2a509cf705413190, 0xf253cfbb859126dc
        .quad   0xcef5b54475ae0be7, 0xed642307d43c3f0f
        .quad   0xf8946e2e36fee590, 0x51b5ce3bcb735fbd
        .quad   0x9891d92cbaf8f90d, 0x53fcb83883b01f07
        .quad   0xa04e693ad3d83090, 0x4ed3977f8d18d476
        .quad   0x04e3bb7f5a5029d4, 0xcf8ae9a045f08bc6
        .quad   0x563479d03b06a2fa, 0x2b2f79a7ce0f5a1c
        .quad   0x9aa78fbd10f647b3, 0x8b6f46a81362152d
        .quad   0xdcfcb897713f63ca, 0xcf7a6d16b79d2f47
        .quad   0x0638e7ba5b39bfc7, 0x0655352d380804ae
        .quad   0xe6c6a54247a65311, 0x491f51068b228c2c
        .quad   0x280a51be0b6221f0, 0xffd60a7e3edfdf39
        .quad   0xea01a8210950ce8c, 0x64bb199642a9a684
        .quad   0xa4c21003f3c09863, 0x7d7d6c46faf49066
        .quad   0xd1e319659c520729, 0x83b8f5dc52c65785
        .quad   0xbec1b7a7336244df, 0x54efc1e038ba8d51
        .quad   0x03d16eec75c264e3, 0xcd5418714c7a9e90
        .quad   0x2367e07a828951fa, 0xb643f8dd2551828b
        .quad   0x9ec0acdf68f62828, 0xa18117a67fc3999e
        .quad   0x51715c0076f83af3, 0x3aff6ae271315166
        .quad   0x964e45f9d13c301c, 0x6ebed182f597d3c2
        .quad   0xa916c18c46c29352, 0x3d701cee33f70e1f
        .quad   0x3881ec7d2d77825a, 0x76401a4b5455fe6d
        .quad   0x6598d9120de0ab10, 0xb315aa76f38ad41c
        .quad   0xb93bcf407aeadf48, 0x6b246992e54a02c5
        .quad   0x287ba1b4461e54a8, 0x46e6ef7fc820da9f
        .quad   0x8c4c752159e21485, 0x83e03d878950a81c
        .quad   0x77204475aa6bd8e2, 0x8eabeac691d00f7a
        .quad   0xaf9c239cdbbcafba, 0x6060be535ff909ae
        .quad   0x608ff25e2bdc4e6d, 0xe3399bae5d54c478
        .quad   0xe9e4957bfd0ea702, 0xd8020b5cd7045217
        .quad   0x7a50fe59e7b6a7ac, 0x19919442806638f7
        .quad   0x969cb0090af4ede6, 0xef6eb08df48ab04d
        .quad   0x04e1caf34bacd3a1, 0x5a0df580e8a9fb18
        .quad   0x12a7773d4e81be20, 0x1063f3cc66299389
        .quad   0x205f909160ee910e, 0x0ffa9b38de85fa07
        .quad   0xcbd283b1125498ac, 0xca901c0eae072c12
        .quad   0xe81589b198573937, 0xad43205e826acb8f
        .quad   0xab1f00170e1d20d7, 0xe66f63938772a031
        .quad   0x0622d6da10535470, 0x4522a4335b3907e3
        .quad   0x06b66935e01d8426, 0xd45929d83c05a7b0
        .quad   0x1f7bbb38fc32d474, 0x342cc63ec85923b4
        .quad   0x7482f15d8ea20f3e, 0xc485014cde6169e2
        .quad   0xe2b89db77b91882a, 0x25de5e3cb215766e
        .quad   0x3b4139db99545bf0, 0x3f4fbcbedfd3f6a3
        .quad   0x697afbf875b69f00, 0x50ef0221d82d8aa4
        .quad   0x80500fdb64daa8d9, 0xd87169887b8be063
        .quad   0x642cbb1a06da0a1b, 0xd83903e962163c3c
        .quad   0x6d2141050f7cad46, 0x9267742dd4501fd5
        .quad   0xbd1a3eff3af6ce49, 0x560f922e528114e7
        .quad   0xaa98ab00cb098542, 0xd6b52ae7c61b1e12
        .quad   0x574d8870e16af8b6, 0xdbe29acf80b48da5
        .quad   0x9c5e4735b2a96435, 0x4914dda049761d39
        .quad   0xc40b8eed193b4a77, 0x59c7227e98c75b78
        .quad   0x800eb01dd5cd72ec, 0xd427ca237d35f4d5
        .quad   0x6ce01aec8cf271ea, 0x09257a60fff5d81e
        .quad   0xab35d4850c80edfb, 0x752d0c0d6366531b
        .quad   0x029c4f20a7a3c487, 0xb2b9df18f22037e5
        .quad   0xbc02782954f2de40, 0x38ec5ca11037a585

// Block 3: 64 entries
        .quad   0x9d312d071f4787cb, 0xbb309a61409b348d
        .quad   0x84f9cc84e716cf70, 0x6a17565c183a19e5
        .quad   0xeef50f98546534bc, 0xfc15c6b2645f998e
        .quad   0xecd3f2e4ed40b6c8, 0xcacc09bd6b9735d0
        .quad   0xaa5dbcdec87320cf, 0x1749bfbe867917b9
        .quad   0x5af06026d4eff542, 0x38c0c347b8f3cb31
        .quad   0x0882a867f9602111, 0x431055f9853f69e2
        .quad   0x9c3c6a70b649d0de, 0xda34210bed3c58b6
        .quad   0x3f18cde89209011c, 0xac16e9b91fd488c4
        .quad   0xbed4f7bb2ca44f3b, 0xbb78ee136c9f6628
        .quad   0x47fd80c04f3c5b34, 0x687d31b929eface3
        .quad   0x5dbfffc158c7af42, 0xc4d321b297e9a8a9
        .quad   0x60bfb87a3837fb88, 0xdb0ef8f000583935
        .quad   0xe2e15c2ce3581298, 0xcf724eb177eb57e6
        .quad   0xac1c6ed6fe383c56, 0x906353a36d8aa45d
        .quad   0xfd75db75452f4543, 0x87e4640a0b3c5180
        .quad   0x81663867a35fbd07, 0x536587a6d7c34ddf
        .quad   0xa2e1ec87b65152a9, 0xb1e4029da1724948
        .quad   0xda185bada730bd6f, 0xf4e004a73a1e83c7
        .quad   0x1cced1973e49e37a, 0xe0e7fcb7ca2bfd25
        .quad   0x9f8c1b8abf0aaad4, 0x45a1901e3fcfea65
        .quad   0x83118d5f083d1b93, 0xd25a4b59acadedb4
        .quad   0xb0c2e9b560333aa2, 0x2c72ed93c6994f99
        .quad   0xa24fe971ad908b02, 0xf1dcb7594d6ee45a
        .quad   0xd82a34056ccc4225, 0x1712650fa85468ab
        .quad   0xa1029b905183ada0, 0xb7c609ef8df4f33f
        .quad   0x6717b99486fca59d, 0xe58db0d1a9cfd0c0
        .quad   0x9a8fb41af377ceea, 0xc1bbd22afb4989a2
        .quad   0xed6089898616d451, 0xf4b25d9ca880053a
        .quad   0x509861135f34f6c7, 0x441b09f6133c7729
        .quad   0x4703abd66bf6d04e, 0x4984a25a5762064c
        .quad   0x2647c073c353e806, 0xe9c39e55da18fa38
        .quad   0xb11e539fab8ac5f4, 0x0067c96e356a658f
        .quad   0xe016c7341764c0cb, 0x802a5e584ba71c4c
        .quad   0x156157e1526205da, 0x26149d990af2dd65
        .quad   0x79244e343d11dde6, 0x3c4a3b0d474f97c7
        .quad   0xea29613f477a9563, 0xf208e61d4aaeb16c
        .quad   0xa3f1941176c30d97, 0x8737480f40ce77da
        .quad   0xb9a28c8312d4ff63, 0x387924d067b918aa
        .quad   0x8f9c51c2419db6fb, 0xba7b90a31376d35d
        .quad   0xadd23b765a384d48, 0x6965755b79b55567
        .quad   0x7c9342332bee2ba0, 0x4643d2c465c0b411
        .quad   0xee7c2e68e0198385, 0xbdb8e8c5f77e0458
        .quad   0xd7d5820f22f172d7, 0x50060cd55f942cb9
        .quad   0xeea52ad6d743cae3, 0xda32e5b4dbe2d943
        .quad   0xb517b5dd3cf200c4, 0xb9c36448e5535927
        .quad   0x7c66abca641837b3, 0xdb0c99bd3d79ade7
        .quad   0x2e7610cef0342924, 0x21c75f594b1f2cd5
        .quad   0xbcaee80af7fb27b8, 0x5929739658dcec2b
        .quad   0xb49e7cc1f7753777, 0x078f7ff517ddb5ef
        .quad   0x92b70592679691be, 0x9e042a06e8bc6187
        .quad   0x69b99fe10bb624db, 0xa01f275590245dfd
        .quad   0x26ac3fb3f5e9364e, 0xa22edb9fed243555
        .quad   0xd7a9b52fb103a6a0, 0x4281bbc7e9307ec6
        .quad   0xb3a5a304f96a0355, 0x3af0f5c959ba5ea9
        .quad   0x6230c6bc60e9afde, 0x010b4bbbd6c78303
        .quad   0xaea39e73e3353fe8, 0xdc68a634c3434f08
        .quad   0x9bb68c07f0c36548, 0x2b33871142080521
        .quad   0x5cb8732b4a6992e4, 0xf717c03a3185ea4a
        .quad   0x2c4464d026ed89f5, 0x06912e192206f835
        .quad   0x638e9b7688137e1e, 0x355a5099eebc9ea5
        .quad   0x3ae6f44b6ba62daf, 0x31f91ef073059840
        .quad   0xa2003765ead3cc5f, 0x3506cee912dfde6e
        .quad   0x6294ed8f63a6e056, 0xb68bbcadbbcf9806
        .quad   0x1dd7a708321a361d, 0xce0944db29ed42ab
        .quad   0x178f821b465bd585, 0x1854714f017bde38
        .quad   0xe51b7530fb3830b7, 0x20ea7e9b8a1278bb
        .quad   0xf8dbb35bd533b533, 0x09d173cee16624e3
        .quad   0x03bb2798b6fc3045, 0x58e75aace1157d69
        .quad   0xdd38071202ef004f, 0xa236cda5a047f854
        .quad   0x77cfbf3ee85a3787, 0x7ce6857f71d92af6
        .quad   0xc2545383d0a8a051, 0x4b908b7591bedfe4
        .quad   0x57bf32f2d0ce053d, 0x36751e106a9aec82
        .quad   0x75fb0c578ac85a49, 0x3c66cf3e5004c056
        .quad   0x2a1c9d7014df4450, 0xa127ec530b8e17cb
        .quad   0xbb80f266a604df2d, 0x573484ba5ec54cc5
        .quad   0xd0e924d49e7067c7, 0x2cd06c0ff78688e7
        .quad   0x453b8f319dacb17a, 0xd8e778c0025a7354
        .quad   0xaff208445717c96e, 0xf5f43728f446ba7a
        .quad   0x34c3b7c68e4b0224, 0x56aafd827b24db4a
        .quad   0x00a36f2a0e046424, 0x8dd0fc7a44a19782
        .quad   0x8105e788f0c0c001, 0xb487b071e63c4a45
        .quad   0x5fad8f09d59afe7e, 0x22dcfd641ee3ecdd
        .quad   0x6239fdf48200e8f6, 0x27305d7bb9ce17e8
        .quad   0x6a1d55f24d380fe5, 0x67b2ebf986592c41
        .quad   0xdaa9a5c9895c000a, 0xd04057b1dd257dc5
        .quad   0x07d014d8603d0dd4, 0xdb421aa22bee4327
        .quad   0x4370685472335177, 0xa4f0d06ba1381004
        .quad   0x1d1a88452a897ccd, 0x102b401da9ec810c
        .quad   0x9db663623c18b869, 0x65c0a66a9121bced
        .quad   0x757e09a0f2e4e5fc, 0x4aec2b5d28baa9fa
        .quad   0x8bc55b8e1cdde613, 0xc8caea1787f625f6
        .quad   0xd022f4963e79afbb, 0xe9f742a85136e003
        .quad   0x5f16f93b02f1005e, 0x20d264bb4785635b
        .quad   0xf9df7ee5f36e0613, 0xad98fa0450646c80
        .quad   0x13e30c7983de9f67, 0x4bb194e672c867d0
        .quad   0x410df51cc98f78a8, 0x22d7915d3c8a1949
        .quad   0xa3cf0c595650d200, 0xfc2049efa48f2c3f
        .quad   0xfaaf5c6c9bc0bc32, 0x1abe49509df40d19
        .quad   0x8bfc4035881c11d5, 0xf88566d9135e6127
        .quad   0x7eaa00ed29b5e8bb, 0x6c91855d93c1d050
        .quad   0xab69fbaf4d0ef749, 0xab9f12ffa283e835
        .quad   0xba8d4d49c9a418e4, 0x7643ada84e765614
        .quad   0xd3fec73af5cc4bbd, 0x12d5dca7d6122941
        .quad   0x6d9a3e594e9651ef, 0xa60ea728a85b9abe
        .quad   0xd81f827afdaeb864, 0x8e958772fba92bb3
        .quad   0x95a426aa71b3cbe6, 0x37962d76b669fb9a
        .quad   0x4b66b9628ddde9da, 0x91717a643d5cab68
        .quad   0x65c671c489bf512b, 0xb36ababb3542b003
        .quad   0xcae98b2bd8eb8c50, 0x192d28e82a6b76d1
        .quad   0x702b080e52e82e20, 0x8575f24e8532a2ed
        .quad   0x0f2b535fa9f18c0a, 0xe8fa34687445fcfd
        .quad   0x0c94f3e60ed3cf09, 0xd47e3c703fd632c5
        .quad   0x5a9f78f2796c524e, 0x702b725aabd7abfb
        .quad   0x33639d12c5394d4e, 0x0063e7be5fa3fbcf
        .quad   0x4d0c72f17dc0b107, 0x1e4b6f7bcc3bcd01
        .quad   0xbe220fce9cc26617, 0xc19836b50f02ef03
        .quad   0xc90f675bc22143e6, 0xe51ecd2acddd3d9c
        .quad   0xc893814ffecc8fd7, 0x0df36c01327a569b
        .quad   0x601f8690fb129127, 0xcef001971aacc600
        .quad   0x65729259ee2722cc, 0xe6480bbc98fcaedb
        .quad   0xe2b22646f486102a, 0x9d46c10e962bd402
        .quad   0xec610f90753d15c7, 0x89c161670768e8d4
        .quad   0xe3de3bdcc0efb6ff, 0x11b3ef82dea77802
        .quad   0xa99680b6a4315825, 0xdd53109718e00c9b
        .quad   0x88f4791a25c29718, 0x707ea72c2eb42ff9
        .quad   0xe98a29a999abc050, 0xd85f0bdcd382fe86
        .quad   0x9a6ac060070ced11, 0x17551f100efb3b75
        .quad   0x4cbdb53e6214e8b5, 0xd904232d2b15d735
        .quad   0xa64356d151543303, 0x40e1bb3044a221a5
        .quad   0xed97f167d1a17dc8, 0x9c3c353924d56457
        .quad   0xc8bd1fc4cdae820c, 0x4a950621d2a08cb0
        .quad   0x8155c0861c115c09, 0xb79704300c9e0cea
        .quad   0xbf0b11492c9edfa7, 0x80799c5a65e1d029
        .quad   0x5bff35a93f495560, 0x60c5d82ea5523090
        .quad   0xbee5b7b691423a83, 0x35e09ac794009fa7
        .quad   0x773d4644b2ee0590, 0x0391a46850b831cf
        .quad   0x7ac6afc42c41697a, 0x414ed98727105b83
        .quad   0x9663c928d8ceb32d, 0x2514fae245cb8135
        .quad   0x42855e39ab28c7e8, 0x6eb7eafc3b6f8709
        .quad   0x423e0e1d2c2f81a9, 0x723920dad24c34a6
        .quad   0xbb75627b1c343658, 0x823dac092077f859
        .quad   0xacdb499828373238, 0x46b3285da397aeda
        .quad   0x033f6b33f1ebc613, 0xbefe287f9ecb2c52
        .quad   0xc3ed9720352a2810, 0x16fd7b44f7ca64bd
        .quad   0x303d858267bde5e4, 0x3e47a54f3467ac3f
        .quad   0x94158d468583caaf, 0xd047e5c65351a3d1
        .quad   0x10f75ac14dcc7a4b, 0x578f61ed183b4975
        .quad   0x21540072ed78db3d, 0x0da4d18d549b9087
        .quad   0x7b7db33d8ac9be0d, 0xcc5ecdcd63226513
        .quad   0x155eebf3d08ccad0, 0x84d38b43419ab5fe
        .quad   0x57b888de546b9227, 0xe6cb60e7450a83e5
        .quad   0xca3fe14b361c2a0f, 0x2977bc8e9bcd867b
        .quad   0xc151e250559afbc0, 0x27582feeb9a4f611
        .quad   0xdfefdbe8763fc0c3, 0x606e4adfa17478a6
        .quad   0xe8b5da344f61af4d, 0xecfe1df37435783c
        .quad   0x9ec59957daa65229, 0xde75a30154d85d46
        .quad   0x483c21b6e166609b, 0xf26aa527f4be2223
        .quad   0x4733a712d8a57c16, 0x77495df4a8f155c4
        .quad   0x7b99ae703492a995, 0x7a6449abbaccd4b3
        .quad   0x8e42cbbd1f4b1c69, 0xa63025b9fd11607e
        .quad   0xa8aae9e0e29dee50, 0x6a2200e26f5b4850
        .quad   0x954d4a48214f6358, 0x42554525d921f8d0
        .quad   0xf1d0af7651e2cab8, 0x7994edad00f90c13
        .quad   0x2779c6577a912dfe, 0x776b3e10cf5f9412
        .quad   0x0424b744d3b8a0b6, 0xd6b19eedcf360c94
        .quad   0x58f7fcf5e37cff8a, 0x9bb6b6f26a861f8b
        .quad   0xfc2c6c5042a1def2, 0x45ef384154bfe67d
        .quad   0xad9df4a735fc381f, 0x7f92455981629205
        .quad   0xe81cd5a6191791ec, 0x61805e34939eec27
        .quad   0xed3a3da1b514ad86, 0x652ee0404086a34b
        .quad   0x780a603476d5458d, 0xe788d8926e2a3c51
        .quad   0x97b871826ad451a2, 0x0d7df783bc1dbe33
        .quad   0xddecfb7403bc2076, 0x13d10ea848b3e011
        .quad   0xd9a7f253519289e0, 0x33dd9e08f55a1e36
        .quad   0x5d36fa536ffe5607, 0x46537143b564fd37
        .quad   0x04ce76cdf9369690, 0xdb2824143782a702
        .quad   0x67ca9ab61a7952ab, 0x6f572b76074a7ff3
        .quad   0xbfb4374f2641ff6d, 0x58a0474e6c72a7a2
        .quad   0x70c820ba6704efaf, 0xaf60a2d2eaf98c70
        .quad   0xe17f904840504969, 0x72896359b772bf8c
        .quad   0xb507ab69ab014547, 0xde30942fddbedb4b
        .quad   0x56e559124ed2771a, 0x0cf1f29702dd95c4
        .quad   0x4b98122f3949d6de, 0xac058d8761c654c5
        .quad   0x8d9919b632a48383, 0x9e1020cf14311180
        .quad   0x5241353b9c028824, 0xfa35e47c08b88a61
        .quad   0x03938c57c658de44, 0x48732a17d496c403
        .quad   0x0e14b8e169b0442e, 0x8555a08f45456ed1
        .quad   0xfd54bbb127cb366e, 0xce6ce286514611e8
        .quad   0x31af8405ed307006, 0xd59eb1ecfc49e413
        .quad   0x5be1864aa6a4c2f6, 0x30373e9c772c65a3
        .quad   0x10bb7e68b8513998, 0xa9d7b8cf10aff629
        .quad   0x7356205d926f9532, 0x39e7280fc4fa3cab
        .quad   0x3ec052e79c94746f, 0x96439c6ad054a3da
        .quad   0x317e97f9fd26a1d7, 0x89ee6821511b83c5
        .quad   0xe17a474a873f78c9, 0xff630b426532c70a
        .quad   0x84bb3d7ae8dbb03b, 0x8426c580c1b004aa
        .quad   0x4fa5101f24c4c755, 0x1df33dbc4fdf26da
        .quad   0x7332c75db5b4c6a1, 0x95fc1f54242e5b3f
        .quad   0xdff29338a93dd30a, 0x5d8c41894d59cbaf
        .quad   0x9861195c79730972, 0xc6308edf9a8124fa
        .quad   0x9b3ec4537ed99b60, 0xfae9c2506aa335ca
        .quad   0x6a6230903166f524, 0x30dd39ddb5355bd0
        .quad   0x1912da7801158791, 0x44596e5f534aedb7
        .quad   0x5c8de9ab2913b7f2, 0x3985e79851563226
        .quad   0x75ab6cc1b0087a8f, 0x10b21b7ed9e3ce5c
        .quad   0xfdfbc055898c6395, 0xf47d900836f70f9d
        .quad   0xed88913d09054d70, 0x570515f9805068fd
        .quad   0xddb523052135b52c, 0x6518ba3dbad7a508
        .quad   0x236d4cf7478b8718, 0xb03e692be3c60b7a
        .quad   0x2a6ec7fe23e743ff, 0x0ef66e63d67a2e5d
        .quad   0x522802447fc7f33a, 0x1b221f23e641b6c8
        .quad   0x90ade037fe70a98f, 0x37c1105900508e39
        .quad   0xd8f22bcfe8fc0742, 0xaff4a82c1112c815
        .quad   0x6c1be36d3d58ed07, 0x08c7393094e72f4c
        .quad   0xaf407740a7cc7f28, 0x1c2bdce974530513
        .quad   0x45833acb5cd15d82, 0x6e1e007750575d7a
        .quad   0xa218208046f65071, 0x65865ce7ecd913b0
        .quad   0xd8f8e92940b3250c, 0x4a11e62f9de3e56d
        .quad   0xc3f3ce1bab7745bc, 0x0ccbde424751fecb
        .quad   0x6fbe4562b8f4bb46, 0x7b8f01197f140372
        .quad   0xe7d2d101f7b2f285, 0x2a7bb3dce672497e
        .quad   0x9dd807f23838ae7b, 0x939700107f31ca4d
        .quad   0x900dd8a31294caba, 0x38a93996f8175c85
        .quad   0x7aa1ad7607265055, 0x0515bda694f38ecf
        .quad   0x515a9dcbd724cf8e, 0x9b2007c47fa47f9c
        .quad   0xb21e0a52b03cfd54, 0x00d8474f888aa966
        .quad   0x4421366e75c9f597, 0x7a65e31ad7c995be
        .quad   0x5df752d9b10fc36f, 0xd1a8b9c660aaeac8
        .quad   0x1f6d0c19b3ae67f7, 0x706358ecf894a504
        .quad   0xa6918628d56a9c1a, 0xda0a04fc9dd13136
        .quad   0x865fcbea51eccbe9, 0x846f06eb8781c0c5
        .quad   0x7656455ee1043321, 0xf27c8b321656ecbd
        .quad   0x1a808aab5e847bc9, 0x44b264cc106dffd1
        .quad   0x2025530682d0e379, 0x531c7e440f3620d8
        .quad   0x97eed339c851821f, 0x4e28cd7134818aac
        .quad   0x43a60d1fa01aee5d, 0x62382616079a606a
        .quad   0x47716d879f9bde2f, 0xaf21d8db4103ef5c
        .quad   0x36321e94b1412eb2, 0xb6c16b88bcf9d276
        .quad   0x77d8d5f99f0f89ab, 0x1bd5b7d43bc7ea8e
        .quad   0x14d770772763d3a5, 0xe1bd17356c40adab
        .quad   0xa035b9562074e46f, 0x63ce8da23e737768
        .quad   0xef0855cf60a105fb, 0x5485cbe39a0c6018
        .quad   0xea0854bf6fb2b4d9, 0x8453f51c074a6107
        .quad   0x01548ee5a8b4b70a, 0x6767ea75416dd2c0
        .quad   0x365e8f3db657e50d, 0xd90fda6f16007df4
        .quad   0x2e75d075a68f3994, 0x6447d9abd7e18765
        .quad   0x736fbebef7dac217, 0x5577cf3920966e89
        .quad   0x9d2051647b5b7545, 0x49c5061ea4980e47
        .quad   0xb19800f404addd4c, 0x049a637153b56bcb
        .quad   0x5e3183628efcb198, 0xdd1d1d645e39657e
        .quad   0x8e710b843874728d, 0xd9062c6b2ed7b033
        .quad   0x591f560b52af8927, 0x0c8c61285f3196da
        .quad   0x2502b7338804335a, 0xe7bec5252a7811d1
        .quad   0x31975fdb296acde0, 0x5d6a6c1a29eba407
        .quad   0xd804e22a436310b9, 0xbc2e473f5fb53eb0
        .quad   0x73702ca6f2d58a52, 0xf0f7dcdfdc3d5f0a
        .quad   0x40878df54ce1c651, 0x98f783258ef5e0c3
        .quad   0xe346adac01b953f6, 0x6b996ed7c7e9a6c2
        .quad   0x6081514148c75656, 0x577ff92f72fa2f5a
        .quad   0xd6575cdcdf03179c, 0xb09955e63ec40915
        .quad   0x5614ae4f10a41e34, 0x8f6e73207e62b646
        .quad   0xb826596741b2542b, 0xd1c1504648fbe63e
        .quad   0x721c4306086644a0, 0xfbdb3e1cb749355e
        .quad   0x59ddaefc16f89da6, 0xb7a74d3acc971fdd
        .quad   0x1487f2ef69b23445, 0x1ec447b87d2eb8b7
        .quad   0x2ae1ad7158cec06f, 0xecfb7e2a2e8c1dd3
        .quad   0x5678c634a21fe35c, 0x8bc420ee5c8eeaba
        .quad   0x8eb3f6da43f06ae0, 0x1588ec8313a1e92a
        .quad   0x26c72cd994a50642, 0x6f652c7fee0c9900
        .quad   0x9ee1125a80534598, 0x2289183415470b39
        .quad   0x15ed11577c57d6ce, 0xb531518eb3606174
        .quad   0x191d7b7229a84096, 0x712a4e1404db7a33
        .quad   0x286c6d46bd2d2bc9, 0x02ed6b704f269e8e
        .quad   0x8d85c543e1d0e708, 0x79d2ed4fc3b26d5f
        .quad   0x6ce571069857e537, 0x77ddf01865361d0f
        .quad   0x246ad105c8c1045c, 0x5d3b6d851a4b9809
        .quad   0x354b7297f7310578, 0x38b7db06f7c48f51
        .quad   0xa6d23504b4536aa0, 0x94db542c9852f2ba
        .quad   0xe92c2b26ecaa3504, 0x8f866c4db83a044f
        .quad   0x6f965dcb745e3790, 0xb4a17ee05fad99ff
        .quad   0x49c434f2d1efbaf4, 0x4792a25ad10b78ef
        .quad   0xa2de85d20c8cb95c, 0x5313f3157b1d1faf
        .quad   0x458f3f90a388b09d, 0xb8ff160a6094e383
        .quad   0x8b61c4e3c5400f8b, 0x8fd03fcc665c1dfe
        .quad   0x5ca0ce0843d624ff, 0x6b12a161e2051aa3
        .quad   0x91e728ebbbb98332, 0xad828409010aa778
        .quad   0x6db16015e878910d, 0xa90614d322edb20c
        .quad   0x0f2400c8709c7620, 0x9a8dd1a837e2d99f
        .quad   0xd7d23c9131cc2f08, 0x9e19bc389479b5a6
        .quad   0x21672bfc35e99039, 0x319121ec8fcc2298
        .quad   0xbef84f7ecb790773, 0xc3e25275ffd75d40
        .quad   0x34e6ecbb65269a62, 0xedcf4bda3bd75042
        .quad   0x1a7a7484485d617f, 0x91715d1c098eda3a
        .quad   0xd1033c7813939b62, 0x8c33a42f05f443ee
        .quad   0x85e01a0caf3fb03f, 0xc165b0436f1f5ca5
        .quad   0x13e7b54189882c0c, 0xd51d62662ada47e4
        .quad   0xe32a1bf10a2d5c73, 0xfea406fe47e3ee04
        .quad   0x9aeada5de841f015, 0x632ea3755aa444e9
        .quad   0xf18cfa7a32c05c5e, 0x2fd2f8a08cfc3430
        .quad   0x85e5a5c762be4c59, 0x039f33c8a88a6d6f
        .quad   0xe3dfff3d4172d118, 0x366eab6c6e7926ba
        .quad   0xaabea3e90ce667ad, 0x623b9155ded4ee4b
        .quad   0x4c98334a4128d43b, 0xc8a5b849285c35a8
        .quad   0xc79be83fa10b4117, 0x55b3f2487285fee8
        .quad   0x01c37fcbd76c4f7c, 0xd51fadfe2891289b
        .quad   0xee75b2fa05d7a3b2, 0x341036495525123e
        .quad   0xbbb2fc924c8977e9, 0xeb3ba94f77ecd912
        .quad   0xf766afbe9541ca1b, 0x62684fad6fe2f71c
        .quad   0x7b434909da74a0fd, 0x9be178f7cc800f25
        .quad   0xe0ba497e2c9ceb1c, 0xf4e86a1dbf1bfd7e
        .quad   0xaa5ff4fe8ea3d34c, 0xe149ad5efb4fd5a6
        .quad   0xa9264f6ceecaea56, 0x2ef23ee97aa40d11
        .quad   0x09e55e2e6d6c6404, 0x961be692d450bab5
        .quad   0xa90ee585ec010ccb, 0x78eeb2cb9c8c531a
        .quad   0x7cce79ac5426ffb1, 0xd8e2eb044a9c251a
        .quad   0xabbffa48ee918c31, 0xdfc2cec76761331c
        .quad   0x17dd0bac3bf2a92a, 0xd0e0e64be9d42c54
        .quad   0x7b349812fef4730c, 0xfa2ef26c88c636e0
        .quad   0x2f3a49fe9dee93a3, 0x56ae0ffa4fb3b68b
        .quad   0xc177ef8f232aff5d, 0xf4033e179573514d
        .quad   0x66964566fa81e631, 0x93a3763754b3b5dd
        .quad   0x597cc93f63f4b237, 0x4c4fa95ddd2ecd72
        .quad   0x992beafcb590523c, 0x787b35c27e689394
        .quad   0xf2cad56e6e8cfcab, 0x06e6875446feebb7
        .quad   0x815421676d159c92, 0x77f435ca00df1d3a
        .quad   0x35d80ca2567aca75, 0x5bccad10a322c9c4
        .quad   0x32fa005c914edf27, 0xc1aae9b8673df43c
        .quad   0xbb63a1cfbcb42127, 0x08944e33dbaebddf
        .quad   0x5d2aeb8e8871c114, 0x7e8dba4b7b3085ac
        .quad   0xbcebdaed48583e35, 0x5a11f81d6e30f4af
        .quad   0xd4752a24eb89c7f8, 0x7acf9b65294a70c7
        .quad   0x99f73772f875cba0, 0x529f2f25c0057cb0
        .quad   0x8468547cb05b386e, 0x9ea9fa439412b38d
        .quad   0x36ca76f9dbbae400, 0x03261ac451f6e55c
        .quad   0x78199e3c6b3c8ce7, 0x775aef8f1ed8bff6
        .quad   0x0826a1de3633d127, 0x08000e6c2f9292b0
        .quad   0xa241563465fb9a25, 0xff66111f41456382
        .quad   0x37428d1d06c94ac3, 0x0f27cc01df3df7b8
        .quad   0x7d7a782954805546, 0x05f0541016d2f545
        .quad   0x9f9febdf82fbd57d, 0xe1b1d6d50dbc95da
        .quad   0xfc895b2e16117093, 0x7594331410e2adc1
        .quad   0xf806d7b16eecbbf9, 0xd68eb07b9a10203d
        .quad   0xd6752dd84be520fb, 0x7a1abbe2309f0361
        .quad   0xbc950611707b8a1f, 0x5eb4f392d4e56e5b
        .quad   0x0d69162c4af91d8d, 0x066f5a07f45ae359
        .quad   0x33a1836ef8fc21aa, 0x8c9a5de7542e9d77
        .quad   0xfb5d6a3003297351, 0x78ec989b0cb910d9
        .quad   0x697381ace774f1de, 0xc916666e823ea03a
        .quad   0x12b3424d7e49ee33, 0xd0884a6dd2d9093b
        .quad   0x2a5e5302d00b3ce5, 0xbf131ded7106be6b
        .quad   0x878a591b70147d42, 0x678eed4941da9c49
        .quad   0xe223739a866397d4, 0x1d40dd2390636c18
        .quad   0xc24f501343d77bf0, 0x57668d16d554fd16
        .quad   0xfcc7e24323e8996a, 0x0529e50eafa04f2c
        .quad   0x568eab2edcbf08be, 0xae83a0e41dfb56c3
        .quad   0x69db07be830ab6e0, 0xace73214e38d5694
        .quad   0xf556c3907b32aa87, 0xa6568ca5f83d6ee9
        .quad   0x49c9e9baf239baaf, 0xb6572b06d2251e21
        .quad   0xa659ea3441e70008, 0x6ed219931bd02814
        .quad   0x69c0349a1663bc47, 0x4222dca2c1e753fd
        .quad   0xad6fee9600f06d8d, 0x56ffa78b1ab8c66c
        .quad   0xd816c3defa919903, 0xd9c32035b7cdfda4
        .quad   0xbdc54852d5cecf23, 0xc858ab1f6d7d886f
        .quad   0x07882e51050b299d, 0x10ce91cc46e2edf8
        .quad   0xfd22dd7bde5f11c8, 0x25cbe97c9d712a9c
        .quad   0xd5905a7d33175192, 0xb1ee0d87246c87d4
        .quad   0x4743fd9c32d93fec, 0xc0121764725bc760
        .quad   0xbf3f6fe956de3732, 0x007fcc139b095319
        .quad   0xa2b1869b1891135e, 0xe2805e9df4ac5056
        .quad   0x8328584dd46f0830, 0xc864a5c633aeaf1e
        .quad   0xe0d5367ed3bc3c72, 0xc5fc00819bfd6c4b
        .quad   0xa710e7937a315959, 0x7fe7ba88c11dd24d
        .quad   0x6e053f32c971b8f1, 0x6ca5a7632ffbc56c
        .quad   0x43f278cbd3dc69c7, 0x60effc6f89cc17b0
        .quad   0xd83835b01fa1ef95, 0x2994354a0862fc4d
        .quad   0x45e9b514b59d8b9a, 0x4aceff49a5938c6f
        .quad   0xf299dde960ec667a, 0x9111cb58456177a2
        .quad   0x2edb0fdb9510aec4, 0xf699866482778602
        .quad   0x997e924d7aef8cc5, 0xc527a7aa907492f2
        .quad   0x25bd2bf4d3214e48, 0x9ab986d8a6b8731e
        .quad   0x3a1b2c814cef6b52, 0xc13063713b3ab0d2
        .quad   0xc99a3384f08e4491, 0x2fc170fefc9e0822
        .quad   0xaf9f378deaac6110, 0x050d5d9e4467f01b

// Block 2: 64 entries
        .quad   0x4947a889e599c973, 0xe38a1518bc4618ba
        .quad   0x557de1e0cdb75b3d, 0xd4f0e5f5eed427bc
        .quad   0x2aeccd9ad96c618a, 0x87670b16f0daa83b
        .quad   0x7fd63df872b95b70, 0x70f28f7d2b350a1e
        .quad   0x2cd701769bd7bdce, 0x631a4cc57cb284b0
        .quad   0xc9739fd5909c66b1, 0x7ad772cb5005e1f3
        .quad   0x1b4fb56b36e6d64a, 0x61092fdabe31d340
        .quad   0x99aae30430df1faf, 0xb0e84a681b63124b
        .quad   0x6673a12d55ec03da, 0x388df22b122c9126
        .quad   0x8d536cfc649b1f9a, 0x5638769140267d6f
        .quad   0xc9b909e2177feec1, 0x7b1d83b9ef2cb80b
        .quad   0x54f4cb8b60ad0177, 0x66929305d2864f0c
        .quad   0x3411180b3e597155, 0xc0351f8313b8cdca
        .quad   0x44a102dbae3a7373, 0xa28e14acb5d9ef95
        .quad   0xa978e1e7678db9b1, 0xafc7a68e17abd075
        .quad   0xb4e0a289cf3efa86, 0xba19238dbefb6f34
        .quad   0xb0ee66807b3fabd9, 0x9d69991231bee40b
        .quad   0xe6e7c2ce0d79f62b, 0x03a048f33d6cda2c
        .quad   0x5d386ab5d0de8cb6, 0x3e789b99a3af00ab
        .quad   0xb05d7dca69136eb1, 0x7ea5d51d95fdde34
        .quad   0x4ca61156144d396a, 0xd202cfcbcede492b
        .quad   0x6af0b1e928f04b30, 0x6d6d2886d5448f0f
        .quad   0xf5c5d02edf432d74, 0x53dbf3930eebae40
        .quad   0xe0526440471cbedb, 0xf8705e82bfc40160
        .quad   0x584ea030f4efe412, 0x0f31b89fa52e97b0
        .quad   0x81526370d87bf6d3, 0x57ff914e21973608
        .quad   0xe9297ed7cdfc4676, 0xa188177331909411
        .quad   0x7aaa278323d34962, 0x5dc4aa65834384b1
        .quad   0xf5efad4b7f9788ac, 0x1c62f98249fb0db2
        .quad   0x3187ef2ff05a8a36, 0x728edabd8e5075e6
        .quad   0x8c4bb4fbb5f3f5ed, 0xdd682a499f8c13ed
        .quad   0x4d2b9bcfcaef2730, 0x1bfc2607e3a3e1c5
        .quad   0xaed416afcae4773e, 0xf6e906b7228ea868
        .quad   0x010a62210b8463ef, 0x1bf806b4c78c4bf9
        .quad   0xf192d51f51807ea6, 0xa98eea68b795e610
        .quad   0x05d17bba082f6fd0, 0x7585a27ebb1d2f09
        .quad   0x8639d47e3311a047, 0x7574414f902bd74e
        .quad   0x5808633d8fbd41c4, 0x4809afd95bca8d95
        .quad   0xddd57fdee4d93130, 0x585219f61e8f8acc
        .quad   0x6ceb407492631d58, 0x681b0c234e2d7e6b
        .quad   0xfb3906cc06aa19ff, 0x530c1699d8b0060c
        .quad   0x5fbbac98aecdd5f2, 0xe29509a03698f3df
        .quad   0x044ec9cffbba67b8, 0x0c1bc51c720272de
        .quad   0xffc9edcf3d5280ae, 0x624d3ed6341f689c
        .quad   0x8a6dd8d91111435b, 0x2d3abff7770af7e9
        .quad   0x7cd3d4980b3edbf7, 0x8105a2fff9430a67
        .quad   0x6bcb7ef709db56a7, 0x0d5d1bf52ac21424
        .quad   0x716bd9916a2c5f6f, 0x45f86bae7cfd9f90
        .quad   0x1ff176b3017cf716, 0x7145415af618a8db
        .quad   0xd229469e92b06c48, 0xd4cdaac020037815
        .quad   0x4fdec22a1560e49a, 0x336f76483699a5ca
        .quad   0xafe5e18cc096cc89, 0x5f03cba619f78d55
        .quad   0x793fed5a2f81f2cb, 0x1eadd8a8e4fb792c
        .quad   0x128167d321480cb4, 0x7ea65130e0006a46
        .quad   0x48d54d3ab4d8eee1, 0xd15e1025d3cf3336
        .quad   0x3c54456147905dc8, 0xb09c4192c5169490
        .quad   0x076598b98fcc7bcb, 0x68c3b2862a6df501
        .quad   0x62214f126d669080, 0x307c5336f1eee5fa
        .quad   0x52ba4af7822137b4, 0xbd629c33fac6c7b6
        .quad   0xc7560ffd54f78e0f, 0xd2c9d4f688b5d0af
        .quad   0x9a08b983e177a655, 0x54e8adc548f72930
        .quad   0x26248420b6c61c2c, 0x81ca4db7fd1c4f9d
        .quad   0xafc850317b01ccc7, 0x1c182655224ece83
        .quad   0x0af64b016425c29c, 0x26948319ec761fa4
        .quad   0xe17bbf4b7ba66979, 0x5e57a28654b8865b
        .quad   0x387aed2e2bfc290c, 0xfba86652d42256e1
        .quad   0x62d6f3c46056f51d, 0x5344d315c1ab6ac1
        .quad   0x7ee999e41ccba2a3, 0x4a780dee03f9001c
        .quad   0x25bb0e426ce619c7, 0x0020c5275065cf52
        .quad   0x066d4d47c97b136d, 0xe1e6f84e7ddd3e62
        .quad   0x455846a60a96ad0d, 0x37ce90611f6a31f5
        .quad   0x258b47c79888a73d, 0xc0f68bf1734a81cc
        .quad   0x4438c5274e40e19f, 0xf5c6c96118b9d9fd
        .quad   0x9778ef70ba659b8f, 0xa93fd496fc2828aa
        .quad   0x640183399e6a3114, 0xd8c167d3013acb37
        .quad   0xe9cc6d7f2a955e3b, 0x1c6a3a75c2ea0167
        .quad   0xa6ecfb52a1d9fdd1, 0x3047d0077eb2aec2
        .quad   0xf3f3660bd66b9060, 0xdc604d58c176b288
        .quad   0xe6dca270030fb57b, 0x7edff5de6b606a47
        .quad   0x20e985c2351b05f6, 0x7fbca32335181544
        .quad   0x2ef86576ad3972ca, 0xcc31d01b1b5a77fa
        .quad   0xe356a9071ece3d15, 0xb4f94b1be1e194e1
        .quad   0x1f268bb41a93baee, 0xfc077d3ef7ec29b5
        .quad   0xc75e523765610736, 0x468daaed46d3b80b
        .quad   0x0be43f517370af18, 0x81b9c0f88604de7a
        .quad   0xd89692b106b1dbbd, 0x06904176eeff4ce5
        .quad   0x2c509b4b6fd35443, 0xe5512e57a20e52c3
        .quad   0xdd0ef2ebc6e17996, 0x9530bd4e0fad1015
        .quad   0xa5bff4a2d52f8157, 0xe9740a5272b42816
        .quad   0xb8826015f9815ad3, 0xd56bc4084b0a6f68
        .quad   0x678f7decfee95f15, 0xd5b675c6266242d6
        .quad   0x32d9e4d3b4801756, 0x92143bc47503adae
        .quad   0x04360c8a40e35c38, 0xf019620fcb3d0634
        .quad   0xeab1f75f4fe5344e, 0xcfb27af425381ce7
        .quad   0x0a514ec568a95f71, 0x102b2ed52b2409e0
        .quad   0xaf952c4de83b3002, 0x7fc724caa162ac80
        .quad   0xb0b45ce1b35882c8, 0x9446e7386146d348
        .quad   0x9bb4056f50e48d05, 0x791d542c0dddc2ad
        .quad   0x4586a1698a36f35e, 0x8192fae24a87e697
        .quad   0x16810c231d95b67e, 0x67d2f70a462aa3fa
        .quad   0xb2cbccbf44d5766a, 0x54bd090ef3e99a6f
        .quad   0xed77431792e99c1e, 0xb891a073f9e01596
        .quad   0x99d69119828df88c, 0x4198560240021c0a
        .quad   0x005dd0b4938f38c5, 0x215af3c47c8d962d
        .quad   0x0aea1a6255821f9d, 0x3aa990a78a45ae8c
        .quad   0x57511c49f0d511ab, 0x39e83432ad889c56
        .quad   0xa2b91e1bfdb2cad1, 0xade6f422cd5937e5
        .quad   0xa21795e8d9d1ae10, 0xe8b1598069073b5f
        .quad   0x54071ffe2c281791, 0x94e865f324b0c180
        .quad   0x5e7f41b2f0bb065a, 0x014879093a0e13b8
        .quad   0xef106d569d0befb9, 0xa3115cd847e2beb3
        .quad   0x7120b091d7b40057, 0x72904fabbff1fdd5
        .quad   0x5bc92a1a44cb4caa, 0xd766cf26ea9cb4c6
        .quad   0x932459b04459fe8a, 0xe5600f553503ff5e
        .quad   0xd138723222afbf2e, 0xb712db4457010a69
        .quad   0xf3b2e2ae68b6835a, 0xffb0722c1883c59d
        .quad   0xc510562761ed62ab, 0x252cf48684a52fae
        .quad   0x8a6d1e6d99a4127e, 0x15369c37786ff636
        .quad   0xa0b1322260b7ac42, 0x3706c311a2f23d48
        .quad   0xb6b5d12f59b38603, 0x42291e9cab7d0c66
        .quad   0x704e8e04def4570a, 0x22f94d1a59af04e6
        .quad   0xc45bdc3e5ea29973, 0x928451e408099c0a
        .quad   0x376f1ffb73ba0937, 0xcaa6bd1a7199b3aa
        .quad   0x6ead6e968fdc400e, 0xd309df36056f705a
        .quad   0x48e3fef69874e7c4, 0x77495413aad0c0a9
        .quad   0x63074814eee60863, 0x0c17ad9e6931bb4a
        .quad   0x3be5e6eb84e726e3, 0x9d89344c3e983243
        .quad   0xf80bc91c5d7294f3, 0xb6965154a30e0e0a
        .quad   0x9b89b5094fb181e7, 0x07947783d284284d
        .quad   0xef5bd5b3629ba4cb, 0xb3f7694a1c26ca43
        .quad   0x26f62b8e9b4c83a4, 0x65c501cc4fef5790
        .quad   0x41782e470221158e, 0xfabfd65d633bcfc9
        .quad   0x3453d32841c630cc, 0xa05b2ae46c081e27
        .quad   0x772e429b34c16eda, 0x14225808a878d9f5
        .quad   0x47eb5b123982419a, 0x7d78a3069fc91866
        .quad   0x62deade778bef0b3, 0x1cd04c81cb7fa63e
        .quad   0x1224d8ce66892e22, 0x1532c517a23d8b1b
        .quad   0x3221e59d1bb8985f, 0x1eca829eda1eace7
        .quad   0x6878a25fc226f970, 0x8c86c25630b77167
        .quad   0x327e02f251e2c9a3, 0xe9c7d37b9eb621bc
        .quad   0xc1fe03779deafc77, 0xd265d9eea7158913
        .quad   0x089c866b0bdeea9b, 0x6a42374e6ce6d6b1
        .quad   0x9d7da03e23b4c954, 0x31fd72137badd4e7
        .quad   0x8f0de7e21368842d, 0xae649f92c5e87cc9
        .quad   0x4014313389559fc0, 0x98f989634b9f4768
        .quad   0x388a983713afc5e3, 0xb369a4d44d16f0d2
        .quad   0xd42315055e309936, 0xab5daf33a865e8cb
        .quad   0x69600c4f94e56d55, 0x4416f4fca0fedd3a
        .quad   0xdeeae3d1c73f2286, 0x3b32a9010c828725
        .quad   0x76bb12765e2981cf, 0x7fa901c3bc1fff08
        .quad   0x9ad70d18a127514c, 0xbf71d67944392cee
        .quad   0xaa36afb2bc48cea3, 0xc1c90b4233890c69
        .quad   0x98a4adb39ae64e06, 0x49e665ccec525a86
        .quad   0xa5545973c648517b, 0xd73b6d68abc7c106
        .quad   0x366d039252c87bff, 0x9b394cf8f9a50eea
        .quad   0x811dcdf131223b03, 0x7d0a266482366347
        .quad   0xf374602e9820ec68, 0xad407679ad7ec95a
        .quad   0xefa33ab649c8ef5a, 0xf57e99bdd996c0cd
        .quad   0x454dc357e8f56b04, 0xbc18a276381554aa
        .quad   0x8af0752f4fffc550, 0x5a7e9c6c2ddf498f
        .quad   0xd636f3a1dad581d2, 0xfdd77c204094a66a
        .quad   0x44c7235f775c8ab7, 0xc5c61a3302ea115a
        .quad   0x4ea1d113c322199d, 0x37af9049749b35b9
        .quad   0x573dc5ffe51bc699, 0xdf5364aa7afe08a2
        .quad   0x39f08e5c7f9bd776, 0x955e2776dd06ddc8
        .quad   0xafc7174a339e8025, 0xb184a781ead42c16
        .quad   0x51e0b4d8040f57d4, 0x242a11e284d4b773
        .quad   0xa5a433f040e572b3, 0xae8a87328c7cb610
        .quad   0xc4b0b6b775cddc26, 0x7efb94fcc4e29813
        .quad   0x0e70b6a2db1d31cb, 0x66d87022291f0975
        .quad   0x2a80f829d69e34f6, 0x16fde6c61bdfc9be
        .quad   0x3f893b240454156b, 0xd6e05f65daf747b9
        .quad   0x93d022987dc57673, 0x617293c4da67b77e
        .quad   0xbefec63dd38380d1, 0xb7544ba724083478
        .quad   0x7af012e8ec83dc6d, 0xacf53c60045795aa
        .quad   0xdc45933b3a443680, 0x291d8935325239ab
        .quad   0x70e0e48ce2e565e9, 0x0e6ba8c37c9ce717
        .quad   0x81f762731bac0914, 0x5f59923840e9ba0e
        .quad   0xf2d0666f588d2e8d, 0x597216e8f8fd258f
        .quad   0x7bf32114ba65fad2, 0xb99e34eb7570e408
        .quad   0x9d7fdba8cc3579b8, 0x8404fff864d7d02f
        .quad   0xededd499626748b9, 0x2c19bbfe47e1f613
        .quad   0x65a6f8a85de9efbd, 0x29d1fc5437a132fa
        .quad   0x55220fcc6e098893, 0x98de90134bf14455
        .quad   0x13e7033b0ca67729, 0x66dcb118da467485
        .quad   0x0d188b6b50a0c0a7, 0xed6d9640eb120538
        .quad   0xffb174fe0974387d, 0x54ccd7cfc59c058f
        .quad   0x9add3bff7908eb46, 0xee2da411f5fd59bf
        .quad   0x62c44361b8c7a40f, 0x0699f4138ba61c51
        .quad   0xfadbcb6704ba7930, 0xf24df8bcee9ba87c
        .quad   0x6e7c4af0780815b2, 0x8bc1f1d2243b1cb1
        .quad   0x36bf649dd8dc3353, 0x55b3688cfbbbd296
        .quad   0xd6936a20f2de2409, 0x5842a0a0fb794faa
        .quad   0xafd117093cbef6fa, 0x8fa06b658176d017
        .quad   0xc0b3760f10cd92f6, 0x139885b0b02b0dd3
        .quad   0xb7174fddc0356709, 0x3baf158cc7203f84
        .quad   0x0bd4b1ceda98799a, 0xa31125d128a3081c
        .quad   0x2ded24811fb118f4, 0x4ee9bf1315157f80
        .quad   0x5a85338803624163, 0x01e8dbd27a86fc4e
        .quad   0x820e62e59b4fd3bb, 0x0eacfe8ee378b49f
        .quad   0x2d80d7d9b66a151b, 0x85f14f96526b1c9a
        .quad   0x482a09bff4c648d4, 0x36ec2b57367a9967
        .quad   0x31d7dc1dc87e7de3, 0x77b5830f32d35ef5
        .quad   0x19ad2ed934af4dc8, 0x2821c1514fcdb944
        .quad   0xa398a02362b0881f, 0x3bd985d10c42c864
        .quad   0x50955c181b314d83, 0xa0ec44200232fee0
        .quad   0x62acf21de4284850, 0xd2482ab0acb161ef
        .quad   0xe2f669aa2d0d873f, 0xea26cab38cd08ae2
        .quad   0x05e38f49b7bc721d, 0x611ec86edf54f186
        .quad   0x3726ee4d382a0fe8, 0xefb90da74cde2562
        .quad   0x87f717609cb501a2, 0x7c6c0aab2c810865
        .quad   0xbb9e6063970ec2a0, 0xa6fb3ac72fbb4a32
        .quad   0x129e0c93d7200ff5, 0xfe4fb3cd054a5a1b
        .quad   0x3fdd69732e84d1bc, 0xc9c048c5ae77a786
        .quad   0xb3b6180723635ab4, 0x6847b9780c02fd48
        .quad   0xb1823945354ae536, 0x5e7c14d77fd2f12d
        .quad   0x540934414073dbd3, 0x2e1bbe62aed71192
        .quad   0xb2ea77a80c38ed43, 0x9aab2360bae6c6d0
        .quad   0xdbf276d776ab4a0d, 0x9798515f7859305e
        .quad   0xea8ea3843204c706, 0x6c374d9ac8b09854
        .quad   0x6efa505e953a0b01, 0xeff8f46dd04a716f
        .quad   0x8dedb98786a2730a, 0xaf5dd23bb6493453
        .quad   0x584bc55308121832, 0x528d0aec0eddb97c
        .quad   0xc0a2d6691a745375, 0x0681e0f3bd47e58e
        .quad   0xdc24c29920ef8d55, 0xf600b09be57f4aaa
        .quad   0x998fc1d1129c6289, 0xbebd83d8f0df5bc6
        .quad   0x25d811db65b42293, 0xf30cfe16b4a7c8a1
        .quad   0x6d6002fe9016d343, 0x6a7b91c63cbf5339
        .quad   0x9b24a97514e8bd61, 0x4ce9c6246aa393ca
        .quad   0xaa472265d5d52e08, 0x795344084fc626bb
        .quad   0x609a02bf1bb36ef6, 0xbb66d707ad826ac5
        .quad   0x8aa1b08a79b52e9b, 0x9f16e6e65175cdb0
        .quad   0x06a526fc6a89a6a0, 0xe927fe29ed11e566
        .quad   0x8679b7a2663b8237, 0xf12f663f81ef6b2c
        .quad   0xfb2fb2dc926975fd, 0xa5ca198f43640b8a
        .quad   0xd0cbb445f3b6ae45, 0x2601c9d89a116627
        .quad   0x7f48d751bb4b7e57, 0x3e30ccbc48497c5b
        .quad   0x32f705eb20192eb2, 0xc545c356dfc7c050
        .quad   0xd487bc0d040456e6, 0x7138b0754b4b335c
        .quad   0x24e64cfffcdc21f9, 0xcbe86f5fa2200743
        .quad   0x24d89b97dbf9f9ad, 0xf64d61950f4217cc
        .quad   0xa5168b242632ad33, 0x22120da4edb8d17b
        .quad   0xc16b1bafa6883bcc, 0xefd557e69ab74803
        .quad   0xad9e90f005805034, 0xf9bcfc3e91b6c50a
        .quad   0x32648485ce8fc4bd, 0x081e74d2d4379126
        .quad   0x006ff66983084904, 0xf414fc6a1f2552a9
        .quad   0x0c96fc16976637d6, 0xea72a58d1f8b15f1
        .quad   0x2b12bd4e80c6d3fb, 0x146379cd545f0448
        .quad   0xfdbc6fe9361d384f, 0x09fc8ab41e57cefc
        .quad   0x026311c284d38ecc, 0x8bbef2efd3daaafd
        .quad   0xbf01b4faeb8d17f4, 0x5edb2246fab13ca4
        .quad   0x0efe98b284b771d4, 0x382d37524836ebbd
        .quad   0x2bbbb62cf74b373d, 0x7d364231c52fc430
        .quad   0xe21c53643c429938, 0x2bde5b4f30da40c9
        .quad   0xcbf54bb2aa757dfa, 0x11f2e2999cb1f6c8
        .quad   0xb3ec93bb4755c74f, 0xf40c3ac6fabd9e28
        .quad   0xc14b88dca582f4a5, 0x63f980df13d8838d
        .quad   0x944a81e0e50ec0d4, 0x9c7c3c625cedcee1
        .quad   0x67961160c86f8d87, 0xaa5496281d359f35
        .quad   0x2dd89b83f9b282e6, 0x28123d558f23eab2
        .quad   0x083df884afe7eaa6, 0x322698fa13983892
        .quad   0x51505124c2621665, 0x7122cc5627207e99
        .quad   0x0efc7ba5e2d5e843, 0x9028a47b49c69149
        .quad   0x6d694b009ea1e0c2, 0x89f2a5db1ff347ff
        .quad   0xd774bb1e44f523d1, 0x7cebbac6c49d5d48
        .quad   0x148788a38e745365, 0xa22525bd0b378bb8
        .quad   0xec9a3483c2b39826, 0xd428baad135c85c2
        .quad   0xcb020e7abd6498a8, 0x6451cb201574f6b2
        .quad   0x62f213c3cedc1658, 0xc61c6904bf22b3ac
        .quad   0xce8f29f68fa1359f, 0x5d7148e2f41c6b2c
        .quad   0x201ec05655faf4bb, 0xc98108e72b6ce5c1
        .quad   0x4527570769685f73, 0x00600f7e54f50005
        .quad   0xf7f65af6850bfcc6, 0xd1abef6cd0748aa2
        .quad   0xe4a5580c320314da, 0x4b1e1871af7b7801
        .quad   0x6388e4d7a4adb628, 0x9dbdfa82819d3ac3
        .quad   0x677459da3a42019e, 0x90372d66aece1490
        .quad   0xa04b75008580ec10, 0xa127528aa035e383
        .quad   0x4d69b516d4219231, 0x09aeec985ccea724
        .quad   0x259c778a163a6acb, 0xee313393c6e83237
        .quad   0x258006dcd8a9e0a7, 0x87ea99d19c3c541e
        .quad   0xfb85c1bbc6d5eccb, 0x30c0038400267e8c
        .quad   0x18e8440d88907e97, 0x175c959607f380ef
        .quad   0x827445ad0d504101, 0x913f4d5124706947
        .quad   0xa731ace32fbb223c, 0xa07e690e3052ca91
        .quad   0x5693657a211e62b5, 0xd22e805ef41947e2
        .quad   0xe0f4d1fd725f41ab, 0x016cfcce6156f045
        .quad   0x57bdd4370ac110c8, 0xf17a03ebebfa0aa9
        .quad   0x572398aaf5309fbe, 0x6337d0fe4b21888c
        .quad   0xee5b3f7b649cca71, 0x085959d93b94913c
        .quad   0x1c8a95b5b0c4c6f3, 0xbf65728553e1a687
        .quad   0xe6dacb7fe92347a3, 0xaf3b6a8352d63686
        .quad   0x7f5b667133e919a1, 0x10b826eff9c02187
        .quad   0x4475693057a0657b, 0x3c1bf43b9a2bfc3e
        .quad   0x11fa875eb0a9d29b, 0x8d081e373e84edd6
        .quad   0xf1a9321a87ec1b9b, 0xb81de07afb4736e8
        .quad   0xb97df0f915897c10, 0x765ce9d746dbf9ee
        .quad   0x02883676ca010fcc, 0x697a085ef82a088d
        .quad   0x3db2fe82b6107913, 0x28376069d32f3f5c
        .quad   0x7f6875c6956df3ff, 0x055cf6a883945d6f
        .quad   0x4a723d36b778bb5c, 0x6e90517161416847
        .quad   0x2c8ebcd5720f228a, 0xf97d1dc06e360eb3
        .quad   0x3979b0da9cd5bc3d, 0xd835c7b761452e11
        .quad   0x22ab2cb2f8f97914, 0xd11fb2b06979f01e
        .quad   0x73e1365faf583930, 0xe6e8bb0ac51fdec4
        .quad   0x298772e18bb3bb7c, 0x9e39d42476d48b6e
        .quad   0x338aee1f4e08dfcf, 0xcc70e96624e10014
        .quad   0x96b8aa7c1b700e8e, 0x7c1c971267264ba2
        .quad   0x8e3ca93bc243466e, 0xbc6b6c142063cb3a
        .quad   0x7cd4bcac3fbe2152, 0xf12791c5b81c79d1
        .quad   0x4eccd402e621cf02, 0xc435060cbea97b11
        .quad   0xa3603e2bf90ee410, 0xa3cc8f5d65734705
        .quad   0x60db653f7c8df065, 0x20b6f35355ea70fb
        .quad   0x56b40b0cff3d7093, 0xe108760f6bd293d4
        .quad   0x5b31489c2e9c43e4, 0x618312de1af5712e
        .quad   0x4c2d72c394044f89, 0xb1ac026206d0ff52
        .quad   0x444fcf2429e2fabc, 0x5e4fdb8920747fd8
        .quad   0x85ff679b6310ef40, 0x357cb49d443bcb06
        .quad   0x136f6f853dbc6e70, 0xdb09ad81b09cd830
        .quad   0xd46e42e9663bcd1e, 0xa8ba14666fe98bc2
        .quad   0xa35cb753284379e5, 0x5da1036f9533b8d1
        .quad   0x7ea0e5d0e1978ac6, 0x9a72519775d2c34a
        .quad   0xe3d2b75f947037aa, 0xa3b24f5776a64ad6
        .quad   0xf4aa4fc3cf3c7470, 0x365ea2098dd190d1
        .quad   0x9751538e4a9bdea3, 0xabd43170ad691de4
        .quad   0x48bd2b6399da8d52, 0x76d3b0caca2e4023
        .quad   0x171c8fc24a3b8038, 0x6ef3143aa402491c
        .quad   0x2420695685a6b8f3, 0x64ade9359d4d9084
        .quad   0x09635537f94c93a3, 0x2425748945364f62
        .quad   0x73eb6259f6eb769f, 0xf42f6a941ec73078
        .quad   0xcf164128ddf77028, 0xbba55fd3fe0a985a
        .quad   0x2d31a8e761c48952, 0x46b6fa4b2c9eb195
        .quad   0x077a1fe98c61210f, 0x2673516d4f2422b7
        .quad   0xe9a9601ee0ba16c8, 0x926ea603a690cffe
        .quad   0xb8b05075153aef71, 0xdfbfb83021186000
        .quad   0xf9c6be08b3b9e62a, 0x39fc757aca9f86c8
        .quad   0x07f5609fde72e938, 0x46e06b7572a3c0dc
        .quad   0xf8483ebb68c3fcff, 0x56a640b933256c8b
        .quad   0x31d09f3391cbe809, 0x326e4a3b302e4f89
        .quad   0x57123ae8a3763e0a, 0xddf29c9ff2d06abb
        .quad   0xe0cd810d7d6d4280, 0x09458838a8a4a22e
        .quad   0xd4997a79deb0170a, 0xf754ab2927ae40cc
        .quad   0x3d65a846bb002a2d, 0x70ac346bac31081d
        .quad   0x20ac4eb9616452d0, 0x221a34b296dc7c36
        .quad   0x85807134b810811a, 0x08aca0fb7e684924
        .quad   0x481598edf3289457, 0x3f4fe5e08febe0d1
        .quad   0xe01f59448d245c32, 0xe2164ee48b77143d
        .quad   0x8c1fe1d496a54b0b, 0x8ff6d8c50318ed9e
        .quad   0x59853c1846aa8a99, 0xd98b9990deb00f2e
        .quad   0x765bc820cd3349e2, 0x0f59a7d8b7688c06
        .quad   0xabff76ce10b89d58, 0x326129cce63c3dd1
        .quad   0x54ff2e53304bd17c, 0xdbde68d92abbfbeb
        .quad   0x12a956a37654c124, 0xa40c5da53ced1df3
        .quad   0x5a01e1e169d56baa, 0x94cdda6c0b47e951
        .quad   0x292401433779a56d, 0xedadff809c4c688f
        .quad   0x190ff3fbff053b90, 0x1b97e01d6e5ef9af
        .quad   0xc0cd8d95e163586c, 0x5108c106a98c0fb1
        .quad   0x8a21e705687412d7, 0x567f0e5e3dd400aa
        .quad   0x79a2529368aa8e37, 0x3dae1826feacc271
        .quad   0xc88a935e7cd4ea3c, 0x6fab78e72e4c53d6
        .quad   0x9e6bd5ce6982c759, 0xd791a985ee97eeb9
        .quad   0x11bd9b9ca62a5714, 0x1e413de7eecaec33
        .quad   0x93213e98b6b96d41, 0xdf83514198030660
        .quad   0x041339cbb4ad7514, 0x161efabed6a5e84e
        .quad   0x13489025a964d480, 0x2db09266fab94c0c
        .quad   0xacc85bf68ac2af6c, 0x36697d5d244e1d9f
        .quad   0xb6cd403403c8cec4, 0xb24f36affa2c89cb
        .quad   0x54aa94916ae05bcb, 0xb451ef45fc02e3e6
        .quad   0x0895fa1c719f74aa, 0x420dea43a388480f
        .quad   0xc8e284a0a4e9945b, 0xb2b1319b16ee7357
        .quad   0xc0dee36b699e0bb9, 0x13083c2e1c21ba02
        .quad   0xaa6f5920b7529691, 0xa18fa946beef3465
        .quad   0x194755ebfad7e318, 0x328f888116f20a47
        .quad   0x7e875a4f7960f86a, 0x4037990c5ce83451
        .quad   0xdd56d899612b4da4, 0x1905c77dfb292807
        .quad   0x77208eec32a9c7c6, 0x9f110d359ec3108e
        .quad   0x4320464e3e05a8cb, 0x9aceeb5ed324bda7
        .quad   0x8cf8e1ead5e6a2da, 0xc09cf30967355558
        .quad   0x08e992d7af5c8acd, 0xce3edb8637adc523
        .quad   0x3876fdd6987be13f, 0xa02c2411a24f7730
        .quad   0xceaced708a577c06, 0x1857f4f8f9bb121d
        .quad   0x5cb121a0fa09f66a, 0xaef0516b27a8a1cf
        .quad   0x85c1fac06b7552e8, 0xc8e37bcaaf0faeb5
        .quad   0x7efe6a3695448f0b, 0x983db48fa5346e4f
        .quad   0x6e0298c1245f0b15, 0x9bbc4b394887306d

// Block 1: 64 entries
        .quad   0x83204fbe65c969db, 0xb66546d88b6b24f5
        .quad   0x2e18a030074ee4cd, 0x978cf1acc536f5ad
        .quad   0xb6ea84e7b2aa5679, 0x06c2830b07cd4d29
        .quad   0x7767bac59c2dbed4, 0xcc9bde476c4eddc6
        .quad   0xdead5dfa1e607a00, 0x869a1036f422530d
        .quad   0x20a82cf7f2a4d6ac, 0xc0bac56be8288bc1
        .quad   0xf30824075d6d6021, 0xb34629db45af7d2b
        .quad   0xb6644fc3871023da, 0x1b84c9175f753a99
        .quad   0xe7807a832b269ba5, 0x394b381331b94ae4
        .quad   0x79eed1c7674d4697, 0xaa5bd68a3654366c
        .quad   0x4788ff8b65245f82, 0xfd4c9c6885233486
        .quad   0x7c7ae33e6226777a, 0x90cfda4320533f6e
        .quad   0x7ca439d610d4d07a, 0x0ba67ffec798ba02
        .quad   0xff5f32e8613fcfa6, 0x68103029a98f92cb
        .quad   0xdd9de4ba9306735b, 0x28b6e72477c27783
        .quad   0xbdcd4752d682216f, 0x5fa6a32bbb37da07
        .quad   0x1aefc2ef609b6d96, 0xa9dffc8efc9498e3
        .quad   0xd62ca455e4d0c863, 0x4d9a6b6fdb92b5e7
        .quad   0x88c9510e907c56ca, 0xaaf80a47a103a403
        .quad   0xf57c23b797632f20, 0x003a13f58e4edea1
        .quad   0x755d792b645e4ab2, 0xa5fa73202df9b9aa
        .quad   0xe3d167ac6e664870, 0x3fac27fb1dfa956d
        .quad   0xc409a1b083695796, 0xcc858fed9723a473
        .quad   0xe28d432c542abe78, 0x4724cac01a66ee1e
        .quad   0x47086c22171fd863, 0xc75c4bb6e27733ec
        .quad   0xed271446d895d691, 0xd7897baf10c90c99
        .quad   0x85b40529c0a1673f, 0x5ecf9a8f2d82f5d2
        .quad   0x7266381efbe0bf15, 0x5de678637392f82d
        .quad   0x8ed346e108d3ff01, 0xf696345c6600fd6c
        .quad   0x36b9b44d895584d5, 0x789313dff18a9a8d
        .quad   0xfaee68d2cb7f677e, 0x365802342b48a997
        .quad   0x117d4540baa00127, 0xa5e596158c38d37e
        .quad   0x366571912d0fea21, 0xdb4205d8890d7f26
        .quad   0xf36d72713b55fd48, 0x43cbca3271d926bf
        .quad   0xd7486752f9287cb2, 0xeb1dd2015ab35e3a
        .quad   0x69644457a19cd989, 0x6a70d4385a0aeb23
        .quad   0x67e2c37ddfeb515c, 0x064fab53fb4bbbf2
        .quad   0xba05fcd52a99acd0, 0xaa4adb7016b55929
        .quad   0xe8754569eadc0846, 0x33cfd6f26dc5b2a3
        .quad   0x183a78ccfaf0ac00, 0xf1fd293565286867
        .quad   0xb0df2a8409018460, 0x54a2f4008432b3f5
        .quad   0x4ed663da2b6179b4, 0x185663abb9d0c520
        .quad   0x1b4873392eda0ce7, 0x2f95e15179f2e314
        .quad   0x363bc6f7368fd5c2, 0x982bd686dacab759
        .quad   0xac2be6566cf88bc2, 0x436a6b79119d30bd
        .quad   0x396a1e0e956e3dd6, 0x752bab0b877a779c
        .quad   0xdf066d7d358ade71, 0x7c2d67e02258f36e
        .quad   0x04030b5920687fb8, 0xdd8aa9eda2adddf0
        .quad   0xee4f25e0fd8a407f, 0x31bda03d6695c60e
        .quad   0x56f82b409454a649, 0x5845c7e53ccd4432
        .quad   0x61c8aa426695708b, 0xba701992657215ac
        .quad   0x8526f40a8be2f932, 0x613e3edc32eabe22
        .quad   0x1d5675a45def482b, 0x9b9b45385e629130
        .quad   0xb9919375498d74b6, 0x6cd67034efc91abc
        .quad   0x596cac005000ff5f, 0x925daf4c904a8587
        .quad   0x414d799cdca2eb57, 0x2f7aec9fa2bc188d
        .quad   0xc4ff8fc515da2212, 0x1d7beb5ffed95ed8
        .quad   0x541565a8eec4816e, 0x63618e4f4a89fc74
        .quad   0x986811c3071022e9, 0x66114f18951a959d
        .quad   0x9ee223f470f09ff9, 0x47dc45e87caf8f82
        .quad   0xa5232312c9a9b5ac, 0x3b53cd231a71d09e
        .quad   0x5b14fd261062f432, 0x498e9ddd6d633801
        .quad   0x5adca25cc27aaf16, 0x593e5b71c785355f
        .quad   0x2aadd078eec1462c, 0x4f70a8310d27e0c6
        .quad   0xff008c17c9ad07fa, 0x24fee5a6a69b054c
        .quad   0x5002ca9ffdcc5adf, 0xa1abbe6a1cf5cb2b
        .quad   0x25b709fb2f55ac8c, 0xc783cd3c8e4c0c4b
        .quad   0xeedee50c176c5a55, 0xc61373f2ead82870
        .quad   0xfca1b105cbdedb50, 0x3801576ac69536f0
        .quad   0x6c7170815574f785, 0x20127f60370b5714
        .quad   0x215032e527089ce5, 0x8c5db1d3d2284de5
        .quad   0x384d057a1edc9c99, 0x5d5c5cd213f2917e
        .quad   0x5e19f680f40d8e96, 0xb9c421932486a2a7
        .quad   0x4fe4dc2884930c13, 0xfb6c79e2c87589ee
        .quad   0x51eb563f1183054a, 0xcb034f83964fbd29
        .quad   0x1863c78f3ab6292f, 0x29a5e5b9670c3128
        .quad   0x0c662f6343aec176, 0x54914bd4c23f225b
        .quad   0xffe49848d4f68826, 0xc0ec497b5d687ecb
        .quad   0x582cab314d87008f, 0x730f3194aee9ece4
        .quad   0x5264f1690c50d5d3, 0x2a1896b1d8565142
        .quad   0x0af8df38b8cfbd13, 0xe51cca518290f2b6
        .quad   0x6804c323a1c818aa, 0xa7305f8596b50164
        .quad   0x93339137f5581f48, 0x0fb7e5663dc50f87
        .quad   0xc467228d9fc1df95, 0xc4f5f3c3749679a8
        .quad   0x7f03b411660282ef, 0x2e613f29d1d41cdf
        .quad   0x5492700771132068, 0xb1fa7dfc92c9b43e
        .quad   0x4c8d1dbabdaa0f64, 0xdca6605bb9547202
        .quad   0xccbdc7378171f74f, 0x85a8608d8b29fa3b
        .quad   0xf513257042aa3b84, 0x4daf77cef880ac93
        .quad   0xb323ea61ba87e9d8, 0xea82dd0838de6ce9
        .quad   0xedfe811399482642, 0x279af28c430a0441
        .quad   0xf3c29d65d87bbc98, 0x804e39dbcb6d7e93
        .quad   0xe76bcb09d134cbb2, 0x771b4d0100dfae65
        .quad   0x603225da2ef824cf, 0xf6ce5ea39c22934b
        .quad   0x7ab231f4dad80b73, 0xb544def6c6033892
        .quad   0x523af4250bb8d2eb, 0xb97f60dbb814d548
        .quad   0x451de46cc67f25f4, 0x264c0981dd86323c
        .quad   0xb40a7ca66dc73a18, 0x9465e5947cd827ca
        .quad   0xd8b3587c98babc5d, 0x5a3eee67b1db2f05
        .quad   0x09b18add5ceda439, 0x83ae32b621388ae0
        .quad   0xe599a759c56fcbb4, 0xb778e38e22e7f915
        .quad   0xd3ff8b71288555d8, 0x1a1322b51cc6b273
        .quad   0xc115baa967d9d64c, 0x7a43995366db7ca6
        .quad   0xdf90c9ec8061d4eb, 0xa8070726e89a94d1
        .quad   0x32b3e6efb42dab42, 0xa3f636cef1b71b10
        .quad   0x3dddf2e9281f81db, 0xd3cf7628460f25e0
        .quad   0x421a7b00de162bc7, 0x15c191c183a60910
        .quad   0x579dc89485c488b8, 0xa6b8e2bfd12fac20
        .quad   0x9f7010de666202b4, 0x8307eb4963e0daef
        .quad   0x6dc765c18592d798, 0x9aed0b1502cae0a3
        .quad   0xe7390676127c6c02, 0x9f154a6837bea379
        .quad   0x663390bfa45fb00d, 0x67b6e9672f092415
        .quad   0xb97cc3cddd738215, 0xd9aed2e2bbe3bce2
        .quad   0xafa8838dc2b6bd7a, 0xba3aaeb2eff5052f
        .quad   0x062b278923f9a6c2, 0xaddc67cc2ada0514
        .quad   0xc784dc94ef5ba145, 0x1305603c51e0bb93
        .quad   0x218001713d6c770b, 0x79d4a3fc0443ccf7
        .quad   0x03fc3dcbc4a7fcaf, 0x61af6cda9c76a99e
        .quad   0x54a10fc86d3c8e56, 0xdd83b7a3afae8191
        .quad   0x887a798df6a41046, 0x3a946f328123e19f
        .quad   0x0b5e4220ad99cfce, 0xd328927dd0339863
        .quad   0x2b7c8bde3145ace3, 0x95ec6b2f57199022
        .quad   0x4e0df580fc6efa56, 0x6a19814a2f10c5db
        .quad   0x0dae0e35af50341c, 0xd542528a0055d1d1
        .quad   0xf0745866dfa4c10c, 0x15ba8e3829abd60f
        .quad   0x01a8e8f502f26304, 0xc9ff882e07169c6e
        .quad   0x01c56b5fb6b18f14, 0xe8f00b80acb3b42b
        .quad   0x05a5bd434018b3cc, 0x7576256fdc484697
        .quad   0x8dabae8da176c761, 0x0187cffa9d5f11ff
        .quad   0xaacfa90add656f4c, 0x7504573060da5c81
        .quad   0x759d0b9464626624, 0xa4101772b823cdf7
        .quad   0x6f9e89127d380260, 0xf9296b00fd82c852
        .quad   0x8121820f726fe72d, 0xd7d518baab52d2d4
        .quad   0x7ac2083696b2b92f, 0x73f9690e2a898f4b
        .quad   0x0758b758130a702f, 0x03033413e5264744
        .quad   0x6f1580b18abe7f2b, 0xd9fdc39f7b89d628
        .quad   0x47b2e0fdc8ccade0, 0xd89a92801bfe3894
        .quad   0xbc8b5923d15d9867, 0x8e6b25e62bf7c6dc
        .quad   0xc6fc592477921f9e, 0xdd4f3fddfb70bc55
        .quad   0x73874bd97c2a6405, 0x6b08ac9c99e0458b
        .quad   0xd9db43578e1a33d5, 0x7c4c10a5718cc9e0
        .quad   0xe6849003b2f8edbb, 0x15e44b262037b5dd
        .quad   0x12e6a6a4043a30bb, 0x27d40640c0cdf1e0
        .quad   0x867335047a6a1fc0, 0xddf9b6539e6f1b11
        .quad   0x9b27e0d37155f2a3, 0x9e292241982c4adc
        .quad   0x82b0d7b42270c13f, 0xf82d7d729c970d52
        .quad   0x20c50f05e64d02e9, 0xdc4ec93e042f7f0d
        .quad   0x823314bf45d70c8e, 0x8ea71c45d8d746a9
        .quad   0xa6a62bf994b91fe0, 0xcf1ace39d5614129
        .quad   0x7748d05a40a287fa, 0x7a8f18163edbe28a
        .quad   0xbdddd91376d5cb64, 0x50ab97aca3b519f9
        .quad   0xbb0c29b88c8843bb, 0x19822256f2b59caf
        .quad   0x37a0d3f546861045, 0x4d7b704a83308e55
        .quad   0xec30d133aa426607, 0x1f761d6292b22df4
        .quad   0x127b5ee0d849aa17, 0x3b25db9d9498256d
        .quad   0xa1ce0b355e4258cf, 0x55386cbbaf397d90
        .quad   0xb5959234e0243156, 0x7dd4c7d891e33aa6
        .quad   0x30206c9263419346, 0xc9cd473d64c50f5e
        .quad   0xe2136eb8c8ba4c81, 0x5a93e323f507c073
        .quad   0x93f95d492a78576a, 0xb41b43eda5bbc605
        .quad   0xc13de6dda6d854eb, 0x98670bf8b33467bf
        .quad   0x51ebb79b5eeb0735, 0xedb9e09ada1b5026
        .quad   0x709f44c27f70a51a, 0x4596492123f7772e
        .quad   0x706b95c9d3682733, 0xac0bc49717629951
        .quad   0x66a300c5fc963489, 0xb9e03ca9bec45c02
        .quad   0x07d94dcf718e82a3, 0x66a4da36de3542dc
        .quad   0x5facc832ae97873a, 0x9b660d6825230c43
        .quad   0x267671a92fd1dd3c, 0x104857fcb7e40c06
        .quad   0xdac7321aeefe6627, 0xd3a0ee5a4c9b3255
        .quad   0x245b2d29be589061, 0xbe194a133496a9de
        .quad   0x1896729e58b1ff8b, 0x692ee67aa4f8412d
        .quad   0x477d2ae644a84bb6, 0xbcb807053ba88a4e
        .quad   0x76a40d3d64a7c27c, 0xf17bc7a878e28d33
        .quad   0x76c109c48459d552, 0x5f7f651f108303b2
        .quad   0x88221e41d1b4f6b6, 0xfb5e31ecddb2ffdb
        .quad   0xbf455a30ab46e699, 0x68e2762dc54f7710
        .quad   0xa28d9a36978e3f44, 0xb5c30ea1da5da940
        .quad   0x004ef7e890c5bdd5, 0x0ea431fcf8596718
        .quad   0xa0cc7160e8a96a23, 0x9158fba017906422
        .quad   0x2b10f0a8e325f222, 0x92aa2f22cfe0a85d
        .quad   0xc958ffe17f25e727, 0xa561db45d120629b
        .quad   0x5269070491c7bb19, 0x4f847d63d592bf1c
        .quad   0xff0032aa7d6e44d8, 0x2c459152505fdef1
        .quad   0xc0cb49876a81e24b, 0xe020472e0d221d9f
        .quad   0x728b6418070e0bf4, 0x84f42f4010bfcb0a
        .quad   0x07d8ecb2fbd15b92, 0x9df486a7f16f73d9
        .quad   0x12ce0e19e5f70446, 0xa58ab941c853c743
        .quad   0x1d7de2128d807207, 0x6f241ee10c034a7e
        .quad   0x877ecef08a090a23, 0xa4745183e39b5075
        .quad   0x4d141bf2f6b2fbce, 0x78fbd8a0597633a2
        .quad   0x0db26051d98c1a29, 0xb793b60613506fd4
        .quad   0x8c639cbdcf158bb8, 0x972daa3374397988
        .quad   0x0ce75c0f73c7b273, 0x24c1fe98b7748e92
        .quad   0xb0838fc0a5e54167, 0x07fdd8cd87e11e3f
        .quad   0x5ad45de54a9d979e, 0x0646e8131633db91
        .quad   0x50f512ea66a1a51e, 0xad7342ad61f0dd51
        .quad   0xe250767c443ee474, 0x797c0dc723d09ae1
        .quad   0x4ae3b373c55b50f0, 0x383260c9ee07f00f
        .quad   0x74e2011aa1088daf, 0x47e483829679ec16
        .quad   0x693579a805fe88e2, 0x7006f130bc3d9633
        .quad   0xb2155e8d9949096b, 0x8ef770f067dc711d
        .quad   0xf34f4442f79aa3db, 0xc6b8ac16b97de177
        .quad   0x2befc776e744407e, 0x17d9212693c81474
        .quad   0x33280d17118375a4, 0x01a6b5bfa20649c2
        .quad   0xa2c51c51f84d9a7f, 0x899d10eb5ea82bc4
        .quad   0xcb658913e3c149ea, 0x5bba2e9c6a7e271c
        .quad   0x0a7db28367e7bfea, 0xe8c09e8895e329c0
        .quad   0x2bb8e5f235a845bc, 0x66cd3c7c279976d4
        .quad   0x8d2c5a2d6053bea8, 0xbb2e98e02ba34198
        .quad   0xb833d5bb00c7164a, 0x55b58b07000e118d
        .quad   0x0fd3381ef25b99da, 0xa6fd2360d848af88
        .quad   0x56571edb83e74295, 0x056e7c8f5e2ff228
        .quad   0x10cc641ec93a2aef, 0xd3b25183bf2ba433
        .quad   0x2ff683b860bfebbb, 0x0bd5d045bc9f23b7
        .quad   0x25b131340ab20943, 0x4d5b1a96e0df87a6
        .quad   0xf5f17741dfb67a7b, 0xe93978ef2ac4c707
        .quad   0x0a87a32296823437, 0xf2b3fe21296f7bde
        .quad   0xa1bf1510fb48655a, 0x919a2296cfaf8125
        .quad   0x81faf8a9a588064b, 0x131a78bdc9742889
        .quad   0x27a5771389183f1a, 0x467bc5f9b19469b8
        .quad   0x793665c80d6455e5, 0x93c317d7c4f1374b
        .quad   0xe79865d44227913b, 0xacbfa8c74b8231e3
        .quad   0x21ac57ea70b69174, 0x50aa761a830be861
        .quad   0xcebab18789595447, 0xb42fd1a2e6efa55c
        .quad   0xe2f78e5a46253415, 0xfcdbf0c467dd5065
        .quad   0x9c757dfa982d38eb, 0x42b665ea731c49f9
        .quad   0x637b52bed4a31fbb, 0x7f8b6acad5b148f2
        .quad   0x44c679b113ab04b0, 0x461874dcf3836a46
        .quad   0x76742847ede728fc, 0xe316251daa808e21
        .quad   0x077573f074628b89, 0xc3628fef15307f73
        .quad   0x775a72cf34d6f0ea, 0xf95ed7747e29694e
        .quad   0x59956270ccb17e49, 0x51f1e1c25aa72c2f
        .quad   0xd4f383e02e7195c2, 0xfd0ab1a3c39ea674
        .quad   0x1a690b5364cd1f8d, 0xfd1fe832d0a04b37
        .quad   0x83935c84a9eb2a13, 0x8b1ec956c5b5a55d
        .quad   0xccc6403008517d0e, 0x32155535d6a720f2
        .quad   0x75708102a2d4efad, 0xaa38f72a7696f7a9
        .quad   0x1dda227e04aa8d4d, 0xa83852f9efbbeb2f
        .quad   0x206cb9c53e428604, 0x2e6d6ca5ea6a27e6
        .quad   0x73b87b6f7553596d, 0xaba7d8ae59c2e4e3
        .quad   0x98d4b9e10ba5296d, 0xfe78a257e9cb3cfa
        .quad   0xf0f117818d376324, 0xee32d518933c8483
        .quad   0x6aae490bb7cff7db, 0xaa5b426c535b791d
        .quad   0x0754dde807bac34f, 0x842d836d99454f4f
        .quad   0xbae5c537058fd99d, 0x8b6032fcc419cd33
        .quad   0xe4ce481cbcd85990, 0x807579b18f43cbac
        .quad   0x66d39cd3b320ae9e, 0xc5fa2f9c14120786
        .quad   0xf4b64ca61381c20f, 0x54270eb73c0c71d2
        .quad   0xd80403836dd8b0bd, 0x2b52b2b1863faf70
        .quad   0x0ca781afd3149b56, 0x281f4e327f7bffc4
        .quad   0xef32edc63923de0a, 0xd0124cc4dac4842c
        .quad   0xd4655f58ac208120, 0x41c79cbf6d4a031a
        .quad   0x90bf0a3ccdc99cb5, 0x3a862421e0e4a1b1
        .quad   0x4cb494f61de76139, 0xae648b470a16afae
        .quad   0xdd697a2df53b69eb, 0x791b83978e1f6174
        .quad   0x09d8657098874a17, 0x4edc364e06530063
        .quad   0x1ba0f57d644d7e54, 0x17a5d25f53dfb893
        .quad   0x127f9dfca912db56, 0xba4b0e276ca89e5c
        .quad   0x190afb6789eee96d, 0x2ab45982c34b791a
        .quad   0xb990a4dd249a8ffe, 0xd3f8b8dd56a1ee8c
        .quad   0xe6541c5a673d9a27, 0xe8373f39fa43fb86
        .quad   0x68e14eefa4edf799, 0x21fcaa44a6ceba34
        .quad   0x07d01b58bd37fa56, 0x45458c70d3963d00
        .quad   0x136b8b3d49123353, 0x2ac78f92a1349498
        .quad   0x6aa26b350f58e7e8, 0xa687c2d1c626c446
        .quad   0xcd2df643a9a14107, 0x5c93c31324f17d6b
        .quad   0x27068917873dc7a6, 0xb4bd5bf4e2e40829
        .quad   0xbb04aeb14242a167, 0x1f09e2f90c56aca4
        .quad   0x04b135500fc7cc27, 0x5898944ac2ddaf84
        .quad   0x7a34887201584790, 0x4d164d4bef03071c
        .quad   0xa1c42dc1fffea447, 0x554b897b8a89c55b
        .quad   0x6ca6e98c85d89701, 0xf8d09468e44c461a
        .quad   0xc63d2e8d27ecd79d, 0xec1084256809f382
        .quad   0x9a9cc5531becadd5, 0x387f1ba7d7967f98
        .quad   0x162b5a6923cada4a, 0xbb49a69381a1bc51
        .quad   0x0e1923747cbd1d41, 0xdc73bbe9c39143a1
        .quad   0xa91d31d8e146b919, 0xefcac1d8e8147243
        .quad   0x3864622aee9e5a1a, 0x690a3ec5b408e6a5
        .quad   0x16a49f0322ccb035, 0xbe870f4601a4aee1
        .quad   0x4020c2fca944bbfa, 0xdef52e769d7754f0
        .quad   0x17a5796b02108230, 0x89643a379fecd21e
        .quad   0xbb0783685d5c62e1, 0x868df60cb9980aee
        .quad   0xcdbe9bbdd1a80dca, 0x0c70df72eb6537a2
        .quad   0x490eae3d866c80ea, 0xc396bcbf0e07e8bb
        .quad   0x9e7e792938650084, 0x2cfd0e6e9e7868e4
        .quad   0x7e5c4398f9195f00, 0xae50c9c94281c9c2
        .quad   0x73000b48fce3f31e, 0xc761fdf82028d595
        .quad   0xd66408f12296f3db, 0xeb507440e6811aff
        .quad   0x45a5aaf64b0f58ab, 0xdf83ee568a4715df
        .quad   0xe7c0e8604d006e85, 0x3f24ba49e58f6924
        .quad   0xd9a452f75b324eed, 0xf413d277bf554a8d
        .quad   0xaebc205b02844667, 0x419859bbf05b861b
        .quad   0xf1af1beda7a6711f, 0x4764a23f927101ad
        .quad   0xf403c97b4877bc64, 0x99e081cfbad237be
        .quad   0x60427b7b1829dc7f, 0x74627531047ab0f6
        .quad   0xf5a24add406d4461, 0x22136242aaccacaa
        .quad   0x3037145c24bca1ad, 0x2e771692a18c4643
        .quad   0x813d3befa7e3c3d6, 0xa60ce474378abcba
        .quad   0xd1b3132c1185fe76, 0x4e5fe03cf7af43ea
        .quad   0x40158326b0fde8b9, 0x646acebc44c65bdf
        .quad   0x233744c065da369c, 0xdc751f84234bad27
        .quad   0x36964374e86afa1b, 0x7a73ee900b83fc78
        .quad   0xcc67e71743a4c2af, 0x9d3f363c20f6a726
        .quad   0xd007e9137ab0ae8e, 0x6db52793c0b5b4a8
        .quad   0x97d4df9c605cc3c9, 0xa3912752978479e2
        .quad   0xf787f59df74e63be, 0x96448ce7d7b1508e
        .quad   0x94420905fb49952b, 0x12dbe6a6f785a36b
        .quad   0x0987e738cdf1eaac, 0x684b2435e4fd272f
        .quad   0xc37a791e177918f8, 0x6bee87ba151a2430
        .quad   0x91659e3afa1a6db1, 0xed52938ef0b9cd1a
        .quad   0x6a26add3eaed0b1f, 0x4be3e774af337c0a
        .quad   0x722ecf6902334f1b, 0x95b50585e42eb599
        .quad   0xdfa5430e86a18044, 0xb481c59685f85836
        .quad   0x5cf30d8d008657a2, 0x1fb44b0e7d656aa3
        .quad   0x4a1f9966df8b977b, 0x61cb6d26647f478e
        .quad   0x791d727bfb309458, 0x76f8c23d5aed7c36
        .quad   0x68d1d30f9b495d43, 0x7cc8fa7d55147c55
        .quad   0xd7d56a99fa2579e7, 0x09b1e12d1f659b7f
        .quad   0x86f507a0934c2bc3, 0x72c5cbc2a1ac82a1
        .quad   0x6183b8e682782ee6, 0xcc2e33d0b44835d6
        .quad   0x2339380c4a9e0b7d, 0x02b3421efd3b8fb8
        .quad   0x1d88ed4f0508692c, 0xd9a9b03f356203c7
        .quad   0xc4058b076487759f, 0x3080eab5c55aa01b
        .quad   0x378f69289626650c, 0xb724b4ebd275b37c
        .quad   0xfbf8128ccbf3420c, 0x478879558f983c72
        .quad   0x3d6a5e9d623bfe1e, 0xecc2a8ab0dbec501
        .quad   0x8d531c155b02ecc0, 0xac123b9959944def
        .quad   0xdf2019562739ae05, 0x3fe58d3fa175cbc8
        .quad   0x12b4e8fef194b2b9, 0xd526826866e16ae5
        .quad   0xddb6c69415fa5b41, 0xf601dad9668b9d94
        .quad   0xfabbc8d2ee9f2e45, 0xa2d28aa95c97c638
        .quad   0xf7bc5c020847b8cd, 0xa271b9c8eb14bbee
        .quad   0xdef25460ceb7dafe, 0xbb756f6eac486411
        .quad   0x5234e3f5c5d2b495, 0x7abc021e7752652e
        .quad   0x3218c4f0306d6a90, 0x2083aa56895737eb
        .quad   0xa6d2c666012b8835, 0xb93e9c3d2b8a1c28
        .quad   0x73e64ff1260cfe2f, 0xf40f541d491b16bf
        .quad   0xdb2cdb5e2a4cb705, 0xf3c32e421c7885b5
        .quad   0xaaa9f4609e3d1d09, 0xb6aa9f6afabbb936
        .quad   0x6626430ccb00b44b, 0x0dda7279e7523484
        .quad   0xc361204230406aad, 0x7cba504d65ada2e0
        .quad   0x77fbd1d98b1eb84d, 0x504f1b3b9d23d173
        .quad   0x90b5d7f7f586b77b, 0x2410160796bb9fd5
        .quad   0xebef8d10a18f6c4a, 0x6591bdb55c1b25f6
        .quad   0x3a049ab4978a9415, 0x45dee5506dfa7227
        .quad   0x41cefc14f7898a03, 0x996c3ce28df2d9ff
        .quad   0x9314430f8c35398f, 0x9fc050de9f8b06da
        .quad   0x15b54693d4c840dc, 0xbad40a0adaa3b7ff
        .quad   0x12ac46c2893d5429, 0x49e46faa6b95ef75
        .quad   0x5051891c39a52b81, 0xb900980cd04158dc
        .quad   0x3d1d9214c3366a8b, 0x28e503fc3bf3a775
        .quad   0x016452818917dd7d, 0xc53566031f9752b9
        .quad   0x9e8225fb0e9f027c, 0x0d17d95a97d759d3
        .quad   0x654bb64531ec808c, 0x4a0c278584c0b954
        .quad   0x2317576a51afa9c4, 0x0ad6329579a15e2d
        .quad   0x9ae0250f4ee55c06, 0x3071444dba6b7e5d
        .quad   0xeafc892781d1070e, 0xd29c5da8180983cb
        .quad   0xe9253304f5d6261c, 0xeab52bedd8145c3c
        .quad   0x6b8612d592f81448, 0x8cdd42f08d116f9e
        .quad   0x3cc066c5a84309a1, 0xe8784bd9ee86dd97
        .quad   0xedecaa1b355c677a, 0x6e97aeaadc27864a
        .quad   0x9be0027cd29540c7, 0xf8650ed6f6d8152a
        .quad   0xad6bd543d4293c23, 0x9722cdef273efd08
        .quad   0x144f3544dc709aab, 0x979ee39c768d8baf
        .quad   0xc7d52d32d576f74b, 0x0379869a05f9a245
        .quad   0x69a9f7ad59c56814, 0xc93e0902375ea505
        .quad   0xc638fb8688fa1dc4, 0xcfeb503ae3366d9e
        .quad   0xfd42f8d391d9d6d8, 0x4e4dd277dc9ee4fe
        .quad   0x8a1008d101781708, 0x079b10ddda3f3188
        .quad   0xeccc07026be4676b, 0x1fcd54a04b0bff9f
        .quad   0x4c9359f95b96e590, 0xac7a84bcf6cd837e
        .quad   0xddbd9bef3a3405c8, 0x3a714800d28b21e5
        .quad   0x4f482663f01920ee, 0x966e960a58edf964
        .quad   0x9446313fab3b8484, 0x7091c6db696d617f
        .quad   0x9ef4ca2cc616a195, 0xada891ae0532a148
        .quad   0xe60c0f7e5a02bfe8, 0xd576f440648c3fbd
        .quad   0xf9de1d55f28d80a2, 0x2be49721877c7e23
        .quad   0x191576ea333b212d, 0x78a98afbae5e3386
        .quad   0x1524137036ec1f4b, 0xb1d571c6c499fe33
        .quad   0x0dec3e595a763472, 0x39e5ffb91dc5c733
        .quad   0x2c30c24a3740f8f8, 0x2090aa5356077d7c
        .quad   0x9b03c00f37b86f38, 0x0323d3cb13349619
        .quad   0x13211419eb55fa32, 0xe1c9e60cad94d91d
        .quad   0x3f7504fa9a17ec7c, 0x1dd88206286cc850

// Block 0: 64 entries
        .quad   0x8f702db2da21b242, 0x115cc06d745f3a6a
        .quad   0x1670ea7b1aa8b43e, 0x09eb66e2a1f416b9
        .quad   0xde5021aaf0d4b2aa, 0x7bc629cc873a6899
        .quad   0x51874920202097b6, 0x027a2c06de66edf0
        .quad   0xa1b6ef3775f080aa, 0xcd25ac042a70fc2c
        .quad   0xbdfd8c468079ef03, 0xc4644f3249249c1e
        .quad   0xb11b61ac862f2ffb, 0x433afc6ad6edbfb7
        .quad   0x819f6790a68cdd1b, 0xcee2d8f638f910f8
        .quad   0x69f35011cf518a3d, 0x87416272f5c63330
        .quad   0xeb3270ff1b896698, 0xdfb5aadb7c9dc671
        .quad   0x11f862604b614243, 0xa47bcb59d9fe85de
        .quad   0x733ec713ae2314d8, 0x5c789d1beb88ea3b
        .quad   0xa9892458068773c3, 0xe36f2b318573b466
        .quad   0x020668aabb49d307, 0x59fb86926dda4dda
        .quad   0xdb205afa4dbf8441, 0x06816e22b963df8d
        .quad   0xcfe621a4b809b591, 0x91be311dae53dc5e
        .quad   0x2876df9e2b05f843, 0xc55913e3e5f9d7a4
        .quad   0x0214a08efa708b21, 0xe0ec976e1ae7d319
        .quad   0xcdd2bf7d9d078060, 0x3b679aca11f7be74
        .quad   0xfdb604eb620edf1f, 0xc53c38d473de2ed3
        .quad   0x3e20ad80f8969969, 0x875c06a768660541
        .quad   0xda76d3682a110f6e, 0xcf8ca99df3b66f71
        .quad   0x0245a176cc9c8c5d, 0x3bdef30cac909def
        .quad   0xab3f8612cdae20b9, 0x3cf8e064bf59dff9
        .quad   0x76f1cf8f0eae4337, 0xd6a6065f16ff7bba
        .quad   0xe395f8bc4fed9cfc, 0x40a18ff1d6a0b7dc
        .quad   0xfb7578a3e94b6778, 0x71020a986789a7f3
        .quad   0x55461a737895355f, 0xbc5e9b22e0b9630f
        .quad   0xdbb3414282fab748, 0x0ce54b285f2ef3f6
        .quad   0x0a96bec409f3d4ce, 0xec574594297a6a0a
        .quad   0xe8ef0b33915b2a37, 0x4f386be5a5e3cace
        .quad   0xf946d44888a1f77e, 0xce220d6155558523
        .quad   0x624234bb43c471d3, 0xfabae72cac550b3d
        .quad   0xaf51216bfa337f93, 0xe6b39f92ee28a1d8
        .quad   0xd2c3cf16fe121f1c, 0x160346cb4924b0b8
        .quad   0x3757ff0d0aadad5a, 0x49351801f8fb0a4e
        .quad   0x8dfc4089e79c13b1, 0xa5fff46f6ad091c8
        .quad   0x570ab47c78b39849, 0x5dadd9d7b4389611
        .quad   0x408464fefc031bf5, 0xbc6d4e67a6ec684d
        .quad   0x75124c4f06dd7699, 0x7bb4f1bcfc24b0c1
        .quad   0xc32e205440986741, 0x21905cab20752742
        .quad   0x7a03b4895625db89, 0x734be195c31629cf
        .quad   0xb0d8b40da4180b17, 0xd7e7537cde4d2372
        .quad   0x05ce92d3cb7baa18, 0xc3f76f9c28295b99
        .quad   0xe76ded75d73ff527, 0x16701bef6b782467
        .quad   0xc20b9d5b9715fd9e, 0xdf2b58931a75f628
        .quad   0xb710522969ae3294, 0x53ce64ab9c92723d
        .quad   0x7d8b39928e6b3282, 0x5f91d20ed3b51af1
        .quad   0x51e75a4eda55ecbe, 0x4a070b2f0ad1e93b
        .quad   0x22d1e44fd27b19e8, 0xc01baf02fb5ed25a
        .quad   0x3de160e27c3f7e2c, 0x65bec0c0a4ac2dc3
        .quad   0x130f23cd99af9f17, 0xb2455cd7c418ac7c
        .quad   0xc060d8bfd06d34bf, 0x8fa8b3734e9c49b9
        .quad   0x76fabe2e0ad52c0f, 0xf9f7d08e2b452495
        .quad   0x80b6908cd84f1a97, 0x8ee39cf6b520e0c7
        .quad   0xe639a926b6cb1de2, 0x64551c28e54f40d2
        .quad   0xcd72d3c1a47e834b, 0x4aa73bedc2757d00
        .quad   0x2c277de554e91273, 0x31cf2ade19b5e771
        .quad   0x1b4ce5906542f8aa, 0xdca884f5f314b1fe
        .quad   0x9b298d6618808156, 0xcbbfaa8db1eeaa8e
        .quad   0xfff14535766a9d06, 0xde7f8a5132dedbae
        .quad   0x61924ac3f32b9c97, 0x915568c2c6b8a140
        .quad   0x4937eea7dadb4ea1, 0x1d3f071dc38c6076
        .quad   0x18b84adf490d8989, 0xe9f7141e28cbf425
        .quad   0x3cd4bd2640245b9c, 0x7658a485b6d6839b
        .quad   0x9efd98498f9b9bf4, 0x21f54d0d10b49005
        .quad   0xefea0139e7519fd4, 0x8c49baa295f50119
        .quad   0xc0e7b4c1f3675b28, 0x304bf9a866367699
        .quad   0xa0353bd3abae609d, 0xa711c18822d762ba
        .quad   0x16e719b961fbfe67, 0x5f0aadcaf4249b01
        .quad   0x8cad000099894f4d, 0xeeeac09852784db8
        .quad   0xb0b0323ee42828c4, 0xb000859fed14e4ae
        .quad   0x43dd0e9b1d37a4fa, 0x6bb25d53b164e6f4
        .quad   0xf2b1c800e2396b4d, 0xfff0267bd4ed3f14
        .quad   0xe496ca2841ccd384, 0x8bc51b21e4395ec5
        .quad   0x27c25ae3b6ea5927, 0x4f6957f54dc9de7a
        .quad   0xdfa6d78164ab7a2e, 0xa79f24ddb49d6ab2
        .quad   0x5ba1e81919f62b24, 0x58aaad4b81b382e9
        .quad   0x345c416693464e44, 0x56765dae188299ff
        .quad   0x67177824139c70f6, 0x6e3d33c2450e5002
        .quad   0xff922148658397cb, 0x6ee8fc05dcb0fa54
        .quad   0x4c19992e84bf006b, 0x956a4c24bce8f209
        .quad   0x44564b2ef621a259, 0xa5b4b8f4e565b3f8
        .quad   0x457610ba37d6007e, 0xb0242307a77fe394
        .quad   0xae1d5c492f12e5ea, 0x24906255591670bc
        .quad   0x024fa58fd14f1344, 0x3f16320bfd07e967
        .quad   0xc67903157a70b17b, 0xf485b873617164f5
        .quad   0x7d3f595963ee9c82, 0x7cecbb9de9ebdb07
        .quad   0x19704ad2e273df18, 0xd8cac6b62137badf
        .quad   0x4f891af8cfd2c40f, 0x8519c99bb468bf84
        .quad   0xd6edb21016a7809b, 0xf97644aa99e69d0f
        .quad   0x245f7fae1bcc8b07, 0xcdfcacc9c6f40cf1
        .quad   0x320deb9075e0bb77, 0x37dcfe0e2d961aff
        .quad   0xbb06c7b608b71ed0, 0xe308f13419d566ab
        .quad   0xa36508a268a95bae, 0x548c0996d3e39a3d
        .quad   0xf3a7d9857f014047, 0xe5d4a8fc39e4f1dd
        .quad   0x0534a8bc74c72aec, 0x917d9e88d4438f53
        .quad   0x892f7744a074e6ff, 0x2ce668e4ce0462d0
        .quad   0xe2e0d758bffb7c0f, 0x47944e3bf3913c06
        .quad   0xf7f7cbfdd638fc19, 0x91554295e4986c8a
        .quad   0x4222b1bc5cebf336, 0x18df8878e96e7739
        .quad   0x62e22ca4253aefb7, 0xf4ab79b7262cf2e3
        .quad   0xa81c48da6d3bae64, 0x0b594e7db55f88ea
        .quad   0x58b4e2e55797acb5, 0xecc090491e22f7c1
        .quad   0x3c55b4314b93d9c6, 0xd9bdc40b89618be9
        .quad   0xf89849d03d84f1ee, 0x16679d251f3918df
        .quad   0xd5d605c04301c42c, 0x5b1e9afc7f793b50
        .quad   0x35e77db4caa44867, 0xb7cb55926451210f
        .quad   0x89571d93e0f00c23, 0x00044b647f6bc064
        .quad   0xca17f657fd2c0e6d, 0x3ede51cdb1d69b81
        .quad   0x0c3c48d77a9798ce, 0xe036df045fb4c32a
        .quad   0x5e266fc9875747e0, 0x8f77d6edbb4251ff
        .quad   0xc485ad06cff7bc07, 0x090cad860c62cd80
        .quad   0x6b89e73d2f4a4249, 0x47f1dafed8bf1284
        .quad   0xf7e2d79c84a28b89, 0x50898fd90f03e7f9
        .quad   0x7eacb5de0a996d7e, 0xde2749d50d349431
        .quad   0xc5e3f46c43fe583c, 0xff647fe414f78545
        .quad   0x5acc872e93b1a494, 0xc2a934690fcb09e1
        .quad   0xad70ae28ec4c50d2, 0xa639fbec7abe6da6
        .quad   0xaa42f4f05c5c4f4d, 0x04dd261bb72fff79
        .quad   0x3bef073d708a3b6a, 0x5ea0b6726dacaf23
        .quad   0xc3ab7ced49e92b70, 0x4ff6ecf2693f6ad2
        .quad   0xb7531f7b5536b27d, 0xed10233e43565e5f
        .quad   0x422beb7cb1e3402c, 0x74cf325ae2de223a
        .quad   0x296dd2689c49adc1, 0xce0842febbefeeb8
        .quad   0xf3fec42ba7ea8ec8, 0x400126fd870075a0
        .quad   0x4f0b486c0a7a5218, 0xc24d98b020e6ba4d
        .quad   0x34c2a1800a0222b4, 0xc79f940f0c58d536
        .quad   0x35027618d13fef65, 0xc9b2788fe1b5fa09
        .quad   0xa61370909fbf3436, 0xd18bad6bca32163d
        .quad   0x7286d7e090bb407b, 0x7f2cf4adc94886e1
        .quad   0x53a7ceee93908ffb, 0x786a3cea52b69120
        .quad   0x60b31d64ca0159cb, 0x2f910b24c9a45776
        .quad   0x5d2aa67941271ab2, 0x0f4777c157062d52
        .quad   0xcc3c9310e0bffabe, 0x7a74a22082763cb2
        .quad   0x5d14d6678311e6bc, 0xc33c4a46c82fa97c
        .quad   0x979aba2e81b85b09, 0x12d3de46cfd673ee
        .quad   0x9ad84c151b84f8e3, 0x3a9bd99cc55c7478
        .quad   0x08298954a02be0d3, 0xe50cffd426584553
        .quad   0x87647a6a52193deb, 0x5962d924e5f6e8c6
        .quad   0x30febc30da9b911d, 0xf45fdc7bfae6b694
        .quad   0xb9925b744fd77a92, 0x30ec692cb12d43fc
        .quad   0x132b863bde1bc7bb, 0x80604a74b532fba9
        .quad   0x79d59638cefcb3d1, 0x0de785e2390aec23
        .quad   0xd8361737eb8fb822, 0x20175a063ca372b4
        .quad   0x8d89aa3ce73413f0, 0xe439bdb504baa6c9
        .quad   0xca559802dc9b6667, 0xe072891d3645611f
        .quad   0x4eb98b3034cb5e7f, 0x59ab626bccaf1c12
        .quad   0x0a65ff38df9ccf10, 0xe8ef03ea71e2aa53
        .quad   0xff4e56d6cc843d79, 0x151a6f8602254c02
        .quad   0xf8e795b1844858f5, 0xe859b0d60e94e283
        .quad   0x81bd0a9d41cde521, 0xbb0f2b5bf93a84d4
        .quad   0xced785cf9afdfa94, 0xc002db9151902952
        .quad   0x68e13d7a92a82208, 0xe7059d989e397aa2
        .quad   0xfd51392111e0d3ab, 0xd291d894ba7f8f8e
        .quad   0x59bb012083f1f174, 0x053bc816d17e15b3
        .quad   0x781202a5198f4b64, 0x9e25badd4f73ac09
        .quad   0x8ee2afe368a852bf, 0xb69073805f181d78
        .quad   0x4f7ce14a456f1fec, 0x3483bcced7284f96
        .quad   0xdd755e1329cd03ff, 0x527c7c313a98fcc6
        .quad   0x7467856155248d8d, 0x40c61754fcbf1bba
        .quad   0x3230312f2feceb0c, 0x1e52f6078f6a3582
        .quad   0xec9b3ee8edbd5544, 0xfc3109205527950f
        .quad   0xb41f2bf6d3a29982, 0x7202eb921629e499
        .quad   0x6440af3bfb055784, 0xba541b5033ee9ac1
        .quad   0x971814022602d5c2, 0xc0dc4bbcd5b1fedb
        .quad   0xa00fdb350051011a, 0x2533342add969a26
        .quad   0x4a46d7f9b996dee5, 0x0526466e34c67608
        .quad   0xa7bfce796c26e570, 0x8cacd46130fb54cc
        .quad   0xdc4c7f7a151bfaea, 0xc14a259f5598b71a
        .quad   0x0cf82c2f09dc2466, 0xd0f16856c91fe8cb
        .quad   0x4b82b3a0fc67ec39, 0x197f6002523e1edd
        .quad   0xcca7ddb92dd0a645, 0xd4008e5d95f17ac5
        .quad   0xe12948f37b88e408, 0xb356b991139294be
        .quad   0x28e3568ed4d8bbae, 0x784d5195a6f3d4cc
        .quad   0x0d906a8f45c47db8, 0x4511cc6521d0daec
        .quad   0x7b731b1f8a8b3587, 0x7439689bfb1fd2b3
        .quad   0xa32f78ec1d0179c9, 0x8484d9d4e127ed17
        .quad   0x3de66f4c4c9c6ac2, 0x15688ba6f6ae96b1
        .quad   0xf14b3027bd05911e, 0x0e17754b085cf720
        .quad   0x9bb759ac5f294af1, 0x84c182fa308d6bdd
        .quad   0x90bd80b1816b1488, 0x79e4a14672627bfc
        .quad   0x16834284aaa34fb7, 0x09a09941e8ecaa03
        .quad   0x84343de42382a6fb, 0x5ce494295e9a67bd
        .quad   0xff42be537efaf79f, 0xf28aeb87bf1d6210
        .quad   0x40013e9c1c819adc, 0x0c632d1d81d11f11
        .quad   0xe579ba87ed45ee36, 0x480caa95f177e15b
        .quad   0x9ff0c4745bfaadf8, 0x3933600b539ecee7
        .quad   0x5a5e5271c9f971d5, 0x46fa1a787f8c8a52
        .quad   0xa462465676324bc5, 0xb87ef126151517ae
        .quad   0x15d099464adfd00d, 0xf9208c7aa58b34fc
        .quad   0x5cdcf65b6c26b0af, 0xcbfd378d78240c53
        .quad   0x452c880128357297, 0x205d99a5e50a8733
        .quad   0x37707086ba1de1cb, 0x8fc2e290d3fa5e73
        .quad   0xb32c4197d3fd1b37, 0xefea3a9c124d8b8c
        .quad   0x96c653d891bb713e, 0x9a929cb81f16ecbc
        .quad   0xd7c6331024b3489e, 0xd958605a2b2ab995
        .quad   0xe701db853f498b2c, 0x5d9c52ff30575bf4
        .quad   0x58e92633a9f9321c, 0x8059a18740bd0e76
        .quad   0xf7ad3840ecd20d92, 0x50c0cad4bee6174e
        .quad   0xf2aee45c24c3edce, 0x6c8aaf8f3d07e45c
        .quad   0x0aa9e72d5af26098, 0xb81a536778e9fd12
        .quad   0x543aea7a984e5eac, 0x549f4ff039f0a838
        .quad   0xfd936b1ebb86462f, 0x0a6d291ce7b42539
        .quad   0x1b79f749a6d7ecb5, 0x2130bb1d5e5336c1
        .quad   0x9ce4720cddc96ccd, 0x5c3632c79522f49e
        .quad   0xe2e61551eebf2c5a, 0xc47c39b1cdf3a9d9
        .quad   0x4e3e5a0bbe3f32a3, 0xc944afeaae5b306f
        .quad   0x2bfde73f82c36b41, 0xe5a3384d45a6c027
        .quad   0x148aff0d3773f2fc, 0x55807f9323f928ff
        .quad   0x5dc705039fb58806, 0x1c2ccf2c93d078f8
        .quad   0x2e50292e21873203, 0x25f1815f252b42c7
        .quad   0x55a7e6199555c7e2, 0x06df058cdcf09643
        .quad   0xbf2944a282a20907, 0xdc00d0063081025c
        .quad   0xada146221d5d5ad6, 0xb36d039019557d8f
        .quad   0xe8c19d1fbaa808a1, 0x921c87477bfbf637
        .quad   0xf686d15c6aa898bb, 0x6a4cfa29054427d9
        .quad   0x45c65c9827eff787, 0xea4f8a7bb6a566d4
        .quad   0x9a6373894b2f8ba3, 0x7bf47a64f60b2aa3
        .quad   0xfa720259e2b33eb7, 0x199850904ee66960
        .quad   0x50d3d3d9bdd0b49e, 0x9f563b25e9e44020
        .quad   0x5f1a735fbb43bc98, 0x7e114579fd05296b
        .quad   0x86efd7b001647287, 0x5001973ef6f13194
        .quad   0x11bdd548b65ab77c, 0x1c10e6ca56b54205
        .quad   0x1f6a8369403af0a6, 0x27d9147a2302970a
        .quad   0xdaaba87a8301e229, 0x8d8845c45e36e4d4
        .quad   0x9805805704b4984e, 0xb0601531df100153
        .quad   0x96717d2abdfdc03e, 0xce2ebd97126b0577
        .quad   0x568cdc82c1647332, 0x07ded6bfe734ba27
        .quad   0xcd5799ef3eec7969, 0xb7ad7ccfe1490e21
        .quad   0xa7ca727d7b584dcc, 0x4de73175c0804406
        .quad   0x65f95bc9f069b1c6, 0xca776a50296ca300
        .quad   0xb5d4cd2b4dc0d1d1, 0x619bf26acce53c25
        .quad   0x3fb2dddc0ebeca46, 0xd6cd77137952eca1
        .quad   0x815d480d7cfea6ae, 0xff8424798d0a93f1
        .quad   0x63e5bc9347506ec4, 0x708923ac8bef9e06
        .quad   0xef1f50526b707d83, 0xa0c97cbd9199dfc2
        .quad   0x4c423a9c1bf2ca6c, 0xf7b95b94f7651528
        .quad   0xd8196d2b97ad8ef7, 0x9e4032febf2b12e3
        .quad   0x2cfead852610ece2, 0xcd293df079f2c99e
        .quad   0xf488ba9c7f10e427, 0x752a563b5a6c7922
        .quad   0x53b3886447d5ddbd, 0x10baa024194eb579
        .quad   0x3e8d834b71be976b, 0x66e65e7b5ece12bf
        .quad   0xf0eee6b96ee11844, 0x2e84c96e352a693a
        .quad   0x35272653302d1afe, 0xbe23214d85221575
        .quad   0x3365ad768516ee3c, 0x844c20a3e43de029
        .quad   0x49823630be6bb7ba, 0x98caea52eccae976
        .quad   0x7dbcfe56f8e94260, 0x62d3238c4e553a0e
        .quad   0x4ab31c6e31388224, 0x1cdcf603c7a58165
        .quad   0x3c44d5aa65b0f3a2, 0xb0afae1a5d97a235
        .quad   0x47aa820bc534a1f3, 0xe0297ae3ebdee736
        .quad   0x14410909ef691fac, 0x75ec893160f193db
        .quad   0xe00b5bffa5e7fb72, 0xe886b45d966e2c7f
        .quad   0x6ebbc1087fa5307e, 0x7be2486717d2dd7b
        .quad   0x123264e44e07d1de, 0x0379c3e7e79b0d33
        .quad   0xcafc3236791ad59e, 0xd839aa3ee4c9269a
        .quad   0x95291e93f760904e, 0xd0226d57ef30ddba
        .quad   0x45c1b47ce18ec0c0, 0x64578c7e2bf04d42
        .quad   0x86f4b8040ce93f8b, 0x8b815771728043f0
        .quad   0x89969ef59c8e95c3, 0x3c0e89651d8378a7
        .quad   0xc7d9bf374b2901c0, 0xc3f8a5521a493ae2
        .quad   0x4bd41901cacefe4f, 0x06a9bcbcbf281dfc
        .quad   0xdecb478685b320d1, 0x066c0cf2435322ea
        .quad   0xb2490e1fcdb65e73, 0xe73f91fd71667dbb
        .quad   0xce29a7d9641ea6f3, 0x7c5f63e49bd3b05e
        .quad   0x1915b0df8be073bb, 0xaf5bc2576f08ad82
        .quad   0x0b924c5270f9d4da, 0x08e550cc8518146d
        .quad   0x55cde29be9e096ec, 0x605cfbb7bae24dbd
        .quad   0x4e894867089cd574, 0x36cee42c96075048
        .quad   0x56ad25b46cfb5f6f, 0xf67f5b03c7cdb913
        .quad   0xe29c8bd1a7118dec, 0x0bb65b251c599074
        .quad   0x3fe2ac5749283e12, 0x2b70c2e5f38ee191
        .quad   0xea45e214db507422, 0x3681d0ef95cd5227
        .quad   0xac56d1467c904eaf, 0x6a1b242ee4395bd1
        .quad   0x0262c502641464e9, 0xef44dac5ca0ca06e
        .quad   0x506059998d68b737, 0x5f7f6c5110dd0546
        .quad   0xa589b2a0530dc998, 0x12ea98b7328d1308
        .quad   0x5d6c444d42672667, 0x986d8ba005eabc5c
        .quad   0x7e62bf3021fa4c84, 0x0773c6882201d55e
        .quad   0xab31b87410f15bcf, 0x75e11930ff1ae15b
        .quad   0x425a5a46351ea411, 0x6abf34359d06e0c3
        .quad   0xce6bdbac988eb43e, 0x4b63bfeafeed5dd1
        .quad   0x80f0eada8b994a54, 0x33e21db267306849
        .quad   0x41e003c45bb7e202, 0xad8371cbcc35a4a4
        .quad   0x7c3ed72045817795, 0xe24e7fae7b224df6
        .quad   0x9dfb3ebbec44aec8, 0x6e599ccd387defaf
        .quad   0xe5a5278bd8e09612, 0x79a693e7c118d9c0
        .quad   0xf1b6827dbbc1609c, 0xd5d9ce22a3bb572e
        .quad   0xbe51b5f071d37ee7, 0xeab2223ca8b63d95
        .quad   0x63dbbd82d6b9662b, 0x67dd015d92cef0de
        .quad   0xda6b72a9577983da, 0xa40fbd48eeeca284
        .quad   0xbc7d0a878d8d9f83, 0x2a7bb1f35bb9f291
        .quad   0x6d02d3f5e499b6e9, 0x2366840ce1d0217e
        .quad   0xf55779c15f047661, 0x9e959301dc254cab
        .quad   0xc282ce9b6ab147ff, 0xb5748db27e0a9336
        .quad   0xb74308327759c86a, 0xe7b23569d59277b8
        .quad   0xa7435e3631cd3a5d, 0x362f06e54fe3d7d9
        .quad   0x2078fca1409df8cb, 0x0a9fdfad9c1cd0b7
        .quad   0x1600325126a6682c, 0x7a7ca7e85ca549bc
        .quad   0x9458ca03ac7339b0, 0x8ad403f7adc0ca84
        .quad   0xf5ca2bf7abf7b0f6, 0xcd98904c7a4e5de1
        .quad   0x2cd1ea4b2bc6eb43, 0xc928cd2b2a768505
        .quad   0xa23cb418122cf9cd, 0x03e4097e1bece5c4
        .quad   0xa83e7a6354bc929c, 0x568e425ce7275fc3
        .quad   0x1a3bc9c478f7b578, 0x03bb98f24af9d87e
        .quad   0x48e870eb86c7e116, 0x134d70a95b974288
        .quad   0xa315fb9987527ab4, 0x718315c3f12e7e89
        .quad   0xca56fdee0d42460a, 0x9643e4fc8c08e0a2
        .quad   0x1129d4054c8774f1, 0x957e55a6c2c3b235
        .quad   0x3fe3807b505de62a, 0x3f550e5941c2f166
        .quad   0xc2fcdf394d82742f, 0xf9cbefce03a4253e
        .quad   0xfa75166ad24746dd, 0x5b9daad63409661a
        .quad   0x867e2b9d4bd1187a, 0x2279bfc5b9df3163
        .quad   0x2d2c526cc56c395a, 0x0d257385e9586dcb
        .quad   0xb49c103e837d61ea, 0x7f392eb8a4220e07
        .quad   0xf7655f47371dae92, 0xd9754c91e172fb86
        .quad   0x6b83cf4b86f1d14d, 0x7de7a888d77d304c
        .quad   0x695f5f535ff2dda3, 0x581f0f16cfaf7248
        .quad   0xa737b70edc9d28ed, 0xe4249c197ecdf9ae
        .quad   0x6a49d9a86897dd44, 0x675000ee26f53fc7
        .quad   0xde0fd31eea7e91f2, 0x1bd54075be0c390b
        .quad   0xe97bd0bcdb9faf9f, 0xc20f5fa48875ef5b
        .quad   0xd68da9d00eb8310d, 0x4194a113d51fbb83
        .quad   0x2223c1e885bb0bed, 0x6ba4de2c48121b36
        .quad   0xb1f485407e07d600, 0x8754ca0d76b29bba
        .quad   0xc5238d6fb7b723f2, 0x4d241536503419b3
        .quad   0xb96b05fc636a3fc4, 0x862ea30a5c2b4fbf
        .quad   0xc57dba5685ce3220, 0x1d349f8ff05234dc
        .quad   0x4d3748354ca3c32d, 0x957bf4846da86436
        .quad   0x6a9619565eee8da5, 0xb1287ef3aed4de3b
        .quad   0xd6edc3be399b6f63, 0x7c6f537f1318b037
        .quad   0xbd0e14b6e4ec7255, 0x81dc22a7fe5c610d
        .quad   0x1748f5ff18af9be3, 0x6ddc7bb841a8abab
        .quad   0xce25edbbf37a1057, 0x7671028ea6ecb824
        .quad   0x1e381da7f2361efd, 0xcf6167b797c27fb4
        .quad   0x2233bf998eea4aa0, 0x80547b286e25ca42
        .quad   0x46e7b7ea13e35021, 0x159311a3f7047036
        .quad   0x2e3c777122f8d488, 0x9ec018d73e28e97a
        .quad   0x616ea8d1f5bd2231, 0x9ddec424f42cc5dd
        .quad   0x1680546e071a8b0d, 0xbf28aade5366dee6
        .quad   0xd2fa23cd17528c08, 0xac5891c6cd4bb940
        .quad   0xeb558b42d3b44f66, 0x1d5468d275ac2932
        .quad   0xbc750afc4cb6976b, 0x4834286429d39514
        .quad   0x1692b940ac1ac2e2, 0xa85fc57f16e29518
        .quad   0xd4fa3dc415f3ef83, 0x0d85d606a034ba85
        .quad   0x4fc130fb7eae884b, 0x4df27e58426fc02d
        .quad   0xe566eee823f9bdd8, 0xb543d41210d32b1b
        .quad   0xf99f917dacb779d3, 0x96488531d9c35b48
        .quad   0x68462cacd31f97f0, 0xb6b9efd0146a8a3c
        .quad   0xa3c776fb0421d946, 0xc40007e63ef5e921
        .quad   0x20faca9509e1aed7, 0xdb4ffed3a9589bd9
        .quad   0xb3cb9c50da8a75bb, 0xf91e1669899f4976
        .quad   0xab0872298dba705c, 0x3259b09c0b4d5d5a
        .quad   0x2b00e6a304f02152, 0xaf45e5f6c1897d71
        .quad   0x149121a963406fe2, 0x29d6e04da5c4f6f6
        .quad   0x2bd2ca9d95d088b1, 0xfa77757fa8cdd6ae
        .quad   0xada79c13aa639fd8, 0x11dce8b6bcd79e6a
        .quad   0x2e75cd49e10cca72, 0x136e83bedc76942f
        .quad   0x763895bffa7b5344, 0xd59e7453d6aad0c2
        .quad   0xb12076a8f34df189, 0x067c6379f13b0382
        .quad   0x12bf7fe538ed0dc5, 0x434a936e57e97c70
        .quad   0x47c79c8ee8098243, 0x39b4974335d7853c
        .quad   0x4b65c45f0fd95d8a, 0xa1c1071cfa074aa9
        .quad   0xfe0953c6738d7cac, 0x011088ea89b89608
        .quad   0xd189404378fa11d5, 0x54e4315e997b7531
        .quad   0x636826f8b10871bf, 0x14fe977fb218f8db
        .quad   0xfd66c12aa312f4d9, 0x7872f63661713b27
        .quad   0x28b5bd2ab144b267, 0xbc7e54f56827706f
        .quad   0xebd15563fa74999e, 0x633e321a38da060d
        .quad   0xa1e01064c6d5f8cc, 0x782db018ad7efd99
        .quad   0x6a8fcdc9d1789809, 0x1bfdb4d0935168bd
        .quad   0x4630b808b206225d, 0x753489ea071939f3
        .quad   0x28f75cd6627a91a4, 0x29422093916567cd
        .quad   0x0eebe715238eb9c8, 0x407b185202ef1d32
        .quad   0x0d465b636af3d788, 0xcb270cc15bca0111
        .quad   0x18775334e3d707a2, 0xac8a5ea9b445759a
        .quad   0x8b2f0370a7b5cbdb, 0x3e1cc39e8a1a9c6a
        .quad   0xa506ac9aac4e349c, 0xc08745c867f07bac
        .quad   0x1ef191926638e188, 0x38b1db410ef2753b
        .quad   0xc6bf9db9e5978260, 0xc2b96ca7d2bdc812
        .quad   0xd0584f4c5c537c0e, 0xbafe6d2ea5007a68
        .quad   0x443c8cac585b9397, 0xee9f3deb6ecb0f87
        .quad   0xa9ef7a48b739e463, 0x431321ce478c3628
        .quad   0xbb375740311b2378, 0xd6e482d88dd3326b

// -G
        .quad   0x3dd0756649c0b528, 0x20e378e2a0d6ce38
        .quad   0x879c3afc541b4d6e, 0x6454868459a30eff
        .quad   0x812ff723614ede2b, 0x4d3aadc2299e1513
        .quad   0xdcfbc253b4fc5b01, 0x5e40573f844b5653
        .quad   0x745218a9d17c4fae, 0x393cade6970b0026
        .quad   0x227ffdd9c69657bf, 0xd487543da5ea3a16

