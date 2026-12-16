// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery-Jacobian form scalar multiplication for P-384
// Input scalar[6], point[18]; output res[18]
//
// extern void p384_montjscalarmul_alt
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18]);
//
// This function is a variant of its affine point version p384_scalarmul.
// Here, input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain. Thus, if priming indicates
// Montgomery form, x' = (2^384 * x) mod p_384 etc., each point argument
// is a triple (x',y',z') representing the affine point (x/z^2,y/z^3) when
// z' is nonzero or the point at infinity (group identity) if z' = 0.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-384, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_384) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"



        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjscalarmul_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjscalarmul_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjscalarmul_alt)
        .text
        .balign 32

// Size of individual field elements

#define NUMSIZE 48
#define JACSIZE (3*NUMSIZE)

// Intermediate variables on the stack.
// The table is 16 entries, each of size JACSIZE = 3 * NUMSIZE
// Uppercase syntactic variants make x86_att version simpler to generate.

#define SCALARB (0*NUMSIZE)
#define scalarb (0*NUMSIZE)(%rsp)
#define ACC (1*NUMSIZE)
#define acc (1*NUMSIZE)(%rsp)
#define TABENT (4*NUMSIZE)
#define tabent (4*NUMSIZE)(%rsp)

#define TAB (7*NUMSIZE)
#define tab (7*NUMSIZE)(%rsp)

// Temporaries for the conversion of the table to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of
// the current z coordinate together with its square and cube.

#define PRODZ (55*NUMSIZE)
#define INVP (70*NUMSIZE)
#define INVZ (71*NUMSIZE)
#define INVZ2 (72*NUMSIZE)
#define INVZ3 (73*NUMSIZE)

#define res (74*NUMSIZE)(%rsp)

#define NSPACE 75*NUMSIZE

// Avoid using .rep for the sake of the BoringSSL/AWS-LC delocator,
// which doesn't accept repetitions, assembler macros etc.

#define selectblock_xz(I)                         \
        cmpq    $I, %rdi ;                           \
        cmovzq  TAB+JACSIZE*(I-1)(%rsp), %rax ;     \
        cmovzq  TAB+JACSIZE*(I-1)+8(%rsp), %rbx ;   \
        cmovzq  TAB+JACSIZE*(I-1)+16(%rsp), %rcx ;  \
        cmovzq  TAB+JACSIZE*(I-1)+24(%rsp), %rdx ;  \
        cmovzq  TAB+JACSIZE*(I-1)+32(%rsp), %r8 ;   \
        cmovzq  TAB+JACSIZE*(I-1)+40(%rsp), %r9 ;   \
        cmovzq  TAB+JACSIZE*(I-1)+96(%rsp), %r10 ;  \
        cmovzq  TAB+JACSIZE*(I-1)+104(%rsp), %r11 ; \
        cmovzq  TAB+JACSIZE*(I-1)+112(%rsp), %r12 ; \
        cmovzq  TAB+JACSIZE*(I-1)+120(%rsp), %r13 ; \
        cmovzq  TAB+JACSIZE*(I-1)+128(%rsp), %r14 ; \
        cmovzq  TAB+JACSIZE*(I-1)+136(%rsp), %r15

#define selectblock_y(I)                          \
        cmpq    $I, %rdi ;                           \
        cmovzq  TAB+JACSIZE*(I-1)+48(%rsp), %rax ;  \
        cmovzq  TAB+JACSIZE*(I-1)+56(%rsp), %rbx ;  \
        cmovzq  TAB+JACSIZE*(I-1)+64(%rsp), %rcx ;  \
        cmovzq  TAB+JACSIZE*(I-1)+72(%rsp), %rdx ;  \
        cmovzq  TAB+JACSIZE*(I-1)+80(%rsp), %r8 ;   \
        cmovzq  TAB+JACSIZE*(I-1)+88(%rsp), %r9

// The same for the main loop's affine table entries (x and y only)

#define selectblock_xy(I)                         \
        cmpq    $I, %rdi ;                           \
        cmovzq  TAB+JACSIZE*(I-1)(%rsp), %rax ;     \
        cmovzq  TAB+JACSIZE*(I-1)+8(%rsp), %rbx ;   \
        cmovzq  TAB+JACSIZE*(I-1)+16(%rsp), %rcx ;  \
        cmovzq  TAB+JACSIZE*(I-1)+24(%rsp), %rdx ;  \
        cmovzq  TAB+JACSIZE*(I-1)+32(%rsp), %r8 ;   \
        cmovzq  TAB+JACSIZE*(I-1)+40(%rsp), %r9 ;   \
        cmovzq  TAB+JACSIZE*(I-1)+48(%rsp), %r10 ;  \
        cmovzq  TAB+JACSIZE*(I-1)+56(%rsp), %r11 ;  \
        cmovzq  TAB+JACSIZE*(I-1)+64(%rsp), %r12 ;  \
        cmovzq  TAB+JACSIZE*(I-1)+72(%rsp), %r13 ;  \
        cmovzq  TAB+JACSIZE*(I-1)+80(%rsp), %r14 ;  \
        cmovzq  TAB+JACSIZE*(I-1)+88(%rsp), %r15

S2N_BN_SYMBOL(p384_montjscalarmul_alt):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmul_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_standard)
Lp384_montjscalarmul_alt_standard:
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

// Preserve the "res" input argument; others get processed early.

        movq    %rdi, res

// Reduce the input scalar mod n_384, i.e. conditionally subtract n_384.
// Store it to "scalarb".

        movq    (%rsi), %r8
        movq    $0xecec196accc52973, %rax
        subq    %rax, %r8
        movq    8(%rsi), %r9
        movq    $0x581a0db248b0a77a, %rax
        sbbq    %rax, %r9
        movq    16(%rsi), %r10
        movq    $0xc7634d81f4372ddf, %rax
        sbbq    %rax, %r10
        movq    24(%rsi), %r11
        movq    $0xffffffffffffffff, %rax
        sbbq    %rax, %r11
        movq    32(%rsi), %r12
        sbbq    %rax, %r12
        movq    40(%rsi), %r13
        sbbq    %rax, %r13

        cmovcq  (%rsi), %r8
        cmovcq  8(%rsi), %r9
        cmovcq  16(%rsi), %r10
        cmovcq  24(%rsi), %r11
        cmovcq  32(%rsi), %r12
        cmovcq  40(%rsi), %r13

        movq    %r8, SCALARB(%rsp)
        movq    %r9, SCALARB+8(%rsp)
        movq    %r10, SCALARB+16(%rsp)
        movq    %r11, SCALARB+24(%rsp)
        movq    %r12, SCALARB+32(%rsp)
        movq    %r13, SCALARB+40(%rsp)

// Set the tab[0] table entry to the input point = 1 * P

        movq    (%rdx), %rax
        movq    %rax, TAB(%rsp)
        movq    8(%rdx), %rax
        movq    %rax, TAB+8(%rsp)

        movq    16(%rdx), %rax
        movq    %rax, TAB+16(%rsp)
        movq    24(%rdx), %rax
        movq    %rax, TAB+24(%rsp)

        movq    32(%rdx), %rax
        movq    %rax, TAB+32(%rsp)
        movq    40(%rdx), %rax
        movq    %rax, TAB+40(%rsp)

        movq    48(%rdx), %rax
        movq    %rax, TAB+48(%rsp)
        movq    56(%rdx), %rax
        movq    %rax, TAB+56(%rsp)

        movq    64(%rdx), %rax
        movq    %rax, TAB+64(%rsp)
        movq    72(%rdx), %rax
        movq    %rax, TAB+72(%rsp)

        movq    80(%rdx), %rax
        movq    %rax, TAB+80(%rsp)
        movq    88(%rdx), %rax
        movq    %rax, TAB+88(%rsp)

        movq    96(%rdx), %rax
        movq    %rax, TAB+96(%rsp)
        movq    104(%rdx), %rax
        movq    %rax, TAB+104(%rsp)

        movq    112(%rdx), %rax
        movq    %rax, TAB+112(%rsp)
        movq    120(%rdx), %rax
        movq    %rax, TAB+120(%rsp)

        movq    128(%rdx), %rax
        movq    %rax, TAB+128(%rsp)
        movq    136(%rdx), %rax
        movq    %rax, TAB+136(%rsp)

// Compute and record tab[1] = 2 * p, ..., tab[15] = 16 * P

        leaq    TAB+JACSIZE*1(%rsp), %rdi
        leaq    TAB(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    TAB+JACSIZE*2(%rsp), %rdi
        leaq    TAB+JACSIZE*1(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        leaq    TAB+JACSIZE*3(%rsp), %rdi
        leaq    TAB+JACSIZE*1(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    TAB+JACSIZE*4(%rsp), %rdi
        leaq    TAB+JACSIZE*3(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        leaq    TAB+JACSIZE*5(%rsp), %rdi
        leaq    TAB+JACSIZE*2(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    TAB+JACSIZE*6(%rsp), %rdi
        leaq    TAB+JACSIZE*5(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        leaq    TAB+JACSIZE*7(%rsp), %rdi
        leaq    TAB+JACSIZE*3(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    TAB+JACSIZE*8(%rsp), %rdi
        leaq    TAB+JACSIZE*7(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        leaq    TAB+JACSIZE*9(%rsp), %rdi
        leaq    TAB+JACSIZE*4(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    TAB+JACSIZE*10(%rsp), %rdi
        leaq    TAB+JACSIZE*9(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        leaq    TAB+JACSIZE*11(%rsp), %rdi
        leaq    TAB+JACSIZE*5(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    TAB+JACSIZE*12(%rsp), %rdi
        leaq    TAB+JACSIZE*11(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        leaq    TAB+JACSIZE*13(%rsp), %rdi
        leaq    TAB+JACSIZE*6(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    TAB+JACSIZE*14(%rsp), %rdi
        leaq    TAB+JACSIZE*13(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        leaq    TAB+JACSIZE*15(%rsp), %rdi
        leaq    TAB+JACSIZE*7(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

// Add the recoding constant sum_i(16 * 32^i) to the scalar to allow signed
// digits. The digits of the constant, in lowest-to-highest order, are as
// follows; they are generated dynamically to use fewer large constant loads.
//
// 0x0842108421084210
// 0x1084210842108421
// 0x2108421084210842
// 0x4210842108421084
// 0x8421084210842108
// 0x0842108421084210

        movq    $0x1084210842108421, %rax
        movq    %rax, %rcx
        shrq    $1, %rax
        movq    SCALARB(%rsp), %r8
        addq    %rax, %r8
        movq    SCALARB+8(%rsp), %r9
        adcq    %rcx, %r9
        leaq    (%rcx,%rcx), %rcx
        movq    SCALARB+16(%rsp), %r10
        adcq    %rcx, %r10
        leaq    (%rcx,%rcx), %rcx
        movq    SCALARB+24(%rsp), %r11
        adcq    %rcx, %r11
        leaq    (%rcx,%rcx), %rcx
        movq    SCALARB+32(%rsp), %r12
        adcq    %rcx, %r12
        movq    SCALARB+40(%rsp), %r13
        adcq    %rax, %r13
        sbbq    %rdi, %rdi
        negq    %rdi

// Record the top bitfield in %rdi then shift the whole scalar left 4 bits
// to align the top of the next bitfield with the MSB (bits 379..383).

        shldq   $4, %r13, %rdi
        shldq   $4, %r12, %r13
        shldq   $4, %r11, %r12
        shldq   $4, %r10, %r11
        shldq   $4, %r9, %r10
        shldq   $4, %r8, %r9
        shlq    $4, %r8

        movq    %r8, SCALARB(%rsp)
        movq    %r9, SCALARB+8(%rsp)
        movq    %r10, SCALARB+16(%rsp)
        movq    %r11, SCALARB+24(%rsp)
        movq    %r12, SCALARB+32(%rsp)
        movq    %r13, SCALARB+40(%rsp)

// Initialize the accumulator to the corresponding entry using constant-time
// lookup in the table. This top digit, uniquely, is not recoded so there is
// no sign adjustment to make. On the x86 integer side we don't have enough
// registers to hold all the fields; this could be better done with SIMD
// registers anyway. So we do x and z coordinates in one sweep, y in another.
// This is done from the Jacobian table, before its conversion below.

        xorl    %eax, %eax
        xorl    %ebx, %ebx
        xorl    %ecx, %ecx
        xorl    %edx, %edx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        xorl    %r11d, %r11d
        xorl    %r12d, %r12d
        xorl    %r13d, %r13d
        xorl    %r14d, %r14d
        xorl    %r15d, %r15d

        selectblock_xz(1)
        selectblock_xz(2)
        selectblock_xz(3)
        selectblock_xz(4)
        selectblock_xz(5)
        selectblock_xz(6)
        selectblock_xz(7)
        selectblock_xz(8)
        selectblock_xz(9)
        selectblock_xz(10)
        selectblock_xz(11)
        selectblock_xz(12)
        selectblock_xz(13)
        selectblock_xz(14)
        selectblock_xz(15)
        selectblock_xz(16)

        movq     %rax, ACC(%rsp)
        movq     %rbx, ACC+8(%rsp)
        movq     %rcx, ACC+16(%rsp)
        movq     %rdx, ACC+24(%rsp)
        movq     %r8, ACC+32(%rsp)
        movq     %r9, ACC+40(%rsp)
        movq     %r10, ACC+96(%rsp)
        movq     %r11, ACC+104(%rsp)
        movq     %r12, ACC+112(%rsp)
        movq     %r13, ACC+120(%rsp)
        movq     %r14, ACC+128(%rsp)
        movq     %r15, ACC+136(%rsp)

        xorl    %eax, %eax
        xorl    %ebx, %ebx
        xorl    %ecx, %ecx
        xorl    %edx, %edx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d

        selectblock_y(1)
        selectblock_y(2)
        selectblock_y(3)
        selectblock_y(4)
        selectblock_y(5)
        selectblock_y(6)
        selectblock_y(7)
        selectblock_y(8)
        selectblock_y(9)
        selectblock_y(10)
        selectblock_y(11)
        selectblock_y(12)
        selectblock_y(13)
        selectblock_y(14)
        selectblock_y(15)
        selectblock_y(16)

        movq     %rax, ACC+48(%rsp)
        movq     %rbx, ACC+56(%rsp)
        movq     %rcx, ACC+64(%rsp)
        movq     %rdx, ACC+72(%rsp)
        movq     %r8, ACC+80(%rsp)
        movq     %r9, ACC+88(%rsp)

// Convert the table entries to affine form with a single modular inversion
// (Montgomery's simultaneous inversion trick). If P is not the point at
// infinity it has prime order n_384, so all the table entries are finite and
// all their z coordinates are nonzero. If P is the point at infinity the
// affine table is garbage, but that case is detected and fixed at the end.
//
// First compute the prefix products z_0 * ... * z_k for k = 1, ..., 15
// (Montgomery multiplications modulo p_384 throughout).

        leaq    PRODZ(%rsp), %rdi
        leaq    TAB+2*NUMSIZE(%rsp), %rsi
        leaq    TAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    TAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    TAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    TAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    TAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    TAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    TAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*7(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        leaq    TAB+JACSIZE*8+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*8(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*7(%rsp), %rsi
        leaq    TAB+JACSIZE*9+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*9(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*8(%rsp), %rsi
        leaq    TAB+JACSIZE*10+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*10(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*9(%rsp), %rsi
        leaq    TAB+JACSIZE*11+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*11(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*10(%rsp), %rsi
        leaq    TAB+JACSIZE*12+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*12(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*11(%rsp), %rsi
        leaq    TAB+JACSIZE*13+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*13(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*12(%rsp), %rsi
        leaq    TAB+JACSIZE*14+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*14(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*13(%rsp), %rsi
        leaq    TAB+JACSIZE*15+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*14(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montinv_p384)

// Now for k = 15, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert tab[k] in place, x := x / z_k^2, y := y / z_k^3.
// Finally convert tab[0] the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*13(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*15+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[15]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*15(%rsp), %rdi
        leaq    TAB+JACSIZE*15(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*15+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*15+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*12(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*14+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[14]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*14(%rsp), %rdi
        leaq    TAB+JACSIZE*14(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*14+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*14+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*11(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*13+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[13]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*13(%rsp), %rdi
        leaq    TAB+JACSIZE*13(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*13+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*13+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*10(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*12+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[12]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*12(%rsp), %rdi
        leaq    TAB+JACSIZE*12(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*12+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*12+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*9(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*11+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[11]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*11(%rsp), %rdi
        leaq    TAB+JACSIZE*11(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*11+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*11+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*8(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*10+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[10]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*10(%rsp), %rdi
        leaq    TAB+JACSIZE*10(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*10+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*10+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*7(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*9+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[9]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*9(%rsp), %rdi
        leaq    TAB+JACSIZE*9(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*9+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*9+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*8+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[8]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*8(%rsp), %rdi
        leaq    TAB+JACSIZE*8(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*8+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*8+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[7]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*7(%rsp), %rdi
        leaq    TAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[6]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*6(%rsp), %rdi
        leaq    TAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[5]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*5(%rsp), %rdi
        leaq    TAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[4]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*4(%rsp), %rdi
        leaq    TAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[3]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*3(%rsp), %rdi
        leaq    TAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[2]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*2(%rsp), %rdi
        leaq    TAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[1]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*1(%rsp), %rdi
        leaq    TAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+JACSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[0]

        leaq    INVZ2(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB(%rsp), %rdi
        leaq    TAB(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        leaq    TAB+NUMSIZE(%rsp), %rdi
        leaq    TAB+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Main loop over size-5 bitfields: double 5 times then add signed digit
// At each stage we shift the scalar left by 5 bits so we can simply pick
// the top 5 bits as the bitfield, saving some fiddle over indexing.

        movl    $380, %ebp

Lp384_montjscalarmul_alt_mainloop:
        subq    $5, %rbp

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

// Choose the bitfield and adjust it to sign and magnitude

        movq    SCALARB(%rsp), %r8
        movq    SCALARB+8(%rsp), %r9
        movq    SCALARB+16(%rsp), %r10
        movq    SCALARB+24(%rsp), %r11
        movq    SCALARB+32(%rsp), %r12
        movq    SCALARB+40(%rsp), %r13

        movq    %r13, %rdi
        shrq    $59, %rdi
        shldq   $5, %r12, %r13
        shldq   $5, %r11, %r12
        shldq   $5, %r10, %r11
        shldq   $5, %r9, %r10
        shldq   $5, %r8, %r9
        shlq    $5, %r8

        movq    %r8, SCALARB(%rsp)
        movq    %r9, SCALARB+8(%rsp)
        movq    %r10, SCALARB+16(%rsp)
        movq    %r11, SCALARB+24(%rsp)
        movq    %r12, SCALARB+32(%rsp)
        movq    %r13, SCALARB+40(%rsp)

        subq    $16, %rdi
        sbbq    %rsi, %rsi // %rsi = sign of digit (-1 = negative)
        xorq    %rsi, %rdi
        subq    %rsi, %rdi // %rdi = absolute value of digit

// Conditionally select the affine table entry tab[i-1] = i * P in constant
// time; for a zero digit this gives x = y = 0 (not a point on the curve).

        xorl    %eax, %eax
        xorl    %ebx, %ebx
        xorl    %ecx, %ecx
        xorl    %edx, %edx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        xorl    %r11d, %r11d
        xorl    %r12d, %r12d
        xorl    %r13d, %r13d
        xorl    %r14d, %r14d
        xorl    %r15d, %r15d

        selectblock_xy(1)
        selectblock_xy(2)
        selectblock_xy(3)
        selectblock_xy(4)
        selectblock_xy(5)
        selectblock_xy(6)
        selectblock_xy(7)
        selectblock_xy(8)
        selectblock_xy(9)
        selectblock_xy(10)
        selectblock_xy(11)
        selectblock_xy(12)
        selectblock_xy(13)
        selectblock_xy(14)
        selectblock_xy(15)
        selectblock_xy(16)

// Store it to "tabent" with the y coordinate optionally negated.
// This is done carefully to give coordinates < p_384 even in
// the degenerate case y = 0 (when the digit is zero).
// The digits of the prime p_384 are generated dynamically from
// the zeroth via not/lea to reduce the number of constant loads.

        movq     %rax, TABENT(%rsp)
        movq     %rbx, TABENT+8(%rsp)
        movq     %rcx, TABENT+16(%rsp)
        movq     %rdx, TABENT+24(%rsp)
        movq     %r8, TABENT+32(%rsp)
        movq     %r9, TABENT+40(%rsp)

        movq    %r10, %rax
        orq     %r11, %rax
        movq    %r12, %rbx
        orq     %r13, %rbx
        movq    %r14, %rcx
        orq     %r15, %rcx
        orq     %rbx, %rax
        orq     %rcx, %rax
        cmovzq  %rax, %rsi

        movl    $0xffffffff, %eax
        movq    %rax, %rbx
        notq    %rbx
        leaq    (%rax,%rbx), %rdx
        subq    %r10, %rax
        leaq    -1(%rdx), %rcx
        sbbq    %r11, %rbx
        movq    %rdx, %r8
        sbbq    %r12, %rcx
        sbbq    %r13, %rdx
        movq    %r8, %r9
        sbbq    %r14, %r8
        sbbq    %r15, %r9

        testq   %rsi, %rsi
        cmovnzq %rax, %r10
        cmovnzq %rbx, %r11
        cmovnzq %rcx, %r12
        cmovnzq %rdx, %r13
        cmovnzq %r8, %r14
        cmovnzq %r9, %r15

        movq     %r10, TABENT+48(%rsp)
        movq     %r11, TABENT+56(%rsp)
        movq     %r12, TABENT+64(%rsp)
        movq     %r13, TABENT+72(%rsp)
        movq     %r14, TABENT+80(%rsp)
        movq     %r15, TABENT+88(%rsp)

// Add the entry to the accumulator with a mixed addition, putting the
// result in "tabent", then take that as the new accumulator unless the
// digit was zero, in which case the accumulator is left unchanged. The
// digit is kept in %rbx, which the mixed addition preserves.

        movq    %rdi, %rbx
        leaq    TABENT(%rsp), %rdx
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdi
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjmixadd)

        testq   %rbx, %rbx
        movq    ACC(%rsp), %rax
        cmovnzq TABENT(%rsp), %rax
        movq    %rax, ACC(%rsp)
        movq    ACC+8(%rsp), %rax
        cmovnzq TABENT+8(%rsp), %rax
        movq    %rax, ACC+8(%rsp)
        movq    ACC+16(%rsp), %rax
        cmovnzq TABENT+16(%rsp), %rax
        movq    %rax, ACC+16(%rsp)
        movq    ACC+24(%rsp), %rax
        cmovnzq TABENT+24(%rsp), %rax
        movq    %rax, ACC+24(%rsp)
        movq    ACC+32(%rsp), %rax
        cmovnzq TABENT+32(%rsp), %rax
        movq    %rax, ACC+32(%rsp)
        movq    ACC+40(%rsp), %rax
        cmovnzq TABENT+40(%rsp), %rax
        movq    %rax, ACC+40(%rsp)
        movq    ACC+48(%rsp), %rax
        cmovnzq TABENT+48(%rsp), %rax
        movq    %rax, ACC+48(%rsp)
        movq    ACC+56(%rsp), %rax
        cmovnzq TABENT+56(%rsp), %rax
        movq    %rax, ACC+56(%rsp)
        movq    ACC+64(%rsp), %rax
        cmovnzq TABENT+64(%rsp), %rax
        movq    %rax, ACC+64(%rsp)
        movq    ACC+72(%rsp), %rax
        cmovnzq TABENT+72(%rsp), %rax
        movq    %rax, ACC+72(%rsp)
        movq    ACC+80(%rsp), %rax
        cmovnzq TABENT+80(%rsp), %rax
        movq    %rax, ACC+80(%rsp)
        movq    ACC+88(%rsp), %rax
        cmovnzq TABENT+88(%rsp), %rax
        movq    %rax, ACC+88(%rsp)
        movq    ACC+96(%rsp), %rax
        cmovnzq TABENT+96(%rsp), %rax
        movq    %rax, ACC+96(%rsp)
        movq    ACC+104(%rsp), %rax
        cmovnzq TABENT+104(%rsp), %rax
        movq    %rax, ACC+104(%rsp)
        movq    ACC+112(%rsp), %rax
        cmovnzq TABENT+112(%rsp), %rax
        movq    %rax, ACC+112(%rsp)
        movq    ACC+120(%rsp), %rax
        cmovnzq TABENT+120(%rsp), %rax
        movq    %rax, ACC+120(%rsp)
        movq    ACC+128(%rsp), %rax
        cmovnzq TABENT+128(%rsp), %rax
        movq    %rax, ACC+128(%rsp)
        movq    ACC+136(%rsp), %rax
        cmovnzq TABENT+136(%rsp), %rax
        movq    %rax, ACC+136(%rsp)

        testq   %rbp, %rbp
        jne     Lp384_montjscalarmul_alt_mainloop

// That's the end of the main loop, and we just need to copy the result
// in "acc" to the output. However, if the input point was the point at
// infinity (z = 0, still intact in tab[0]) the affine table was garbage,
// so in that case return the point at infinity, all coordinates zero.

        movq    TAB+96(%rsp), %rax
        orq     TAB+104(%rsp), %rax
        orq     TAB+112(%rsp), %rax
        orq     TAB+120(%rsp), %rax
        orq     TAB+128(%rsp), %rax
        orq     TAB+136(%rsp), %rax

        movq    res, %rdi
        movq    ACC(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, (%rdi)
        movq    ACC+8(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 8(%rdi)
        movq    ACC+16(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 16(%rdi)
        movq    ACC+24(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 24(%rdi)
        movq    ACC+32(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 32(%rdi)
        movq    ACC+40(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 40(%rdi)
        movq    ACC+48(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 48(%rdi)
        movq    ACC+56(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 56(%rdi)
        movq    ACC+64(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 64(%rdi)
        movq    ACC+72(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 72(%rdi)
        movq    ACC+80(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 80(%rdi)
        movq    ACC+88(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 88(%rdi)
        movq    ACC+96(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 96(%rdi)
        movq    ACC+104(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 104(%rdi)
        movq    ACC+112(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 112(%rdi)
        movq    ACC+120(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 120(%rdi)
        movq    ACC+128(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 128(%rdi)
        movq    ACC+136(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 136(%rdi)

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
S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmul_alt)
#endif

// Local copies of subroutines, complete clones at the moment

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjadd)

Lp384_montjscalarmul_alt_p384_montjadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(352)
        movq    %rsi, 0x150(%rsp)
        movq    %rdx, 0x158(%rsp)
        movq    0x60(%rsi), %rbx
        movq    0x68(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x78(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x88(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x78(%rsi), %rax
        mulq     0x80(%rsi)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x70(%rsi), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x68(%rsi), %rbx
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x80(%rsi), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x70(%rsi), %rbx
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x78(%rsi), %rax
        mulq     0x88(%rsi)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x80(%rsi), %rax
        mulq     0x88(%rsi)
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
        movq    0x60(%rsi), %rax
        mulq    %rax
        movq    %r8, (%rsp)
        movq    %rax, %r8
        movq    0x68(%rsi), %rax
        movq    %rbp, 0x8(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x70(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x78(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x8(%rsp), %rax
        adcq    (%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rsi
        movq    %rbx, (%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    (%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rsi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rsi
        movq    %r14, (%rsp)
        movq    %r15, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    %rbx, 0x18(%rsp)
        movq    %rbp, 0x20(%rsp)
        movq    %rsi, 0x28(%rsp)
        movq    0x158(%rsp), %rsi
        movq    0x60(%rsi), %rbx
        movq    0x68(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x78(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x88(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x78(%rsi), %rax
        mulq     0x80(%rsi)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x70(%rsi), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x68(%rsi), %rbx
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x80(%rsi), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x70(%rsi), %rbx
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x78(%rsi), %rax
        mulq     0x88(%rsi)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x80(%rsi), %rax
        mulq     0x88(%rsi)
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
        movq    0x60(%rsi), %rax
        mulq    %rax
        movq    %r8, 0xf0(%rsp)
        movq    %rax, %r8
        movq    0x68(%rsi), %rax
        movq    %rbp, 0xf8(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x70(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x78(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    0xf8(%rsp), %rax
        adcq    0xf0(%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rsi
        movq    %rbx, 0xf0(%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    0xf0(%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rsi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rsi
        movq    %r14, 0xf0(%rsp)
        movq    %r15, 0xf8(%rsp)
        movq    %rcx, 0x100(%rsp)
        movq    %rbx, 0x108(%rsp)
        movq    %rbp, 0x110(%rsp)
        movq    %rsi, 0x118(%rsp)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x30(%rsi), %rbx
        movq    0x60(%rcx), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x68(%rcx), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x70(%rcx), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x78(%rcx), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x80(%rcx), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x88(%rcx), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rsi), %rbx
        movq    0x60(%rcx), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x68(%rcx), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x70(%rcx), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x78(%rcx), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x80(%rcx), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x88(%rcx), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rsi), %rbx
        movq    0x60(%rcx), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x68(%rcx), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x70(%rcx), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x78(%rcx), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x80(%rcx), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x88(%rcx), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x48(%rsi), %rbx
        movq    0x60(%rcx), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x68(%rcx), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x70(%rcx), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x78(%rcx), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x80(%rcx), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x88(%rcx), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x50(%rsi), %rbx
        movq    0x60(%rcx), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x68(%rcx), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x70(%rcx), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x78(%rcx), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x80(%rcx), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x88(%rcx), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rsi), %rbx
        movq    0x60(%rcx), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x68(%rcx), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x70(%rcx), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x78(%rcx), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x80(%rcx), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x88(%rcx), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x120(%rsp)
        movq    %r15, 0x128(%rsp)
        movq    %r8, 0x130(%rsp)
        movq    %r9, 0x138(%rsp)
        movq    %r10, 0x140(%rsp)
        movq    %r11, 0x148(%rsp)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x30(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x68(%rsi), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x70(%rsi), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x78(%rsi), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x80(%rsi), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x88(%rsi), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x48(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x50(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x30(%rsp)
        movq    %r15, 0x38(%rsp)
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    0x158(%rsp), %rcx
        movq    (%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x10(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x18(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x20(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x28(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x8(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x10(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x18(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x28(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x60(%rsp)
        movq    %r15, 0x68(%rsp)
        movq    %r8, 0x70(%rsp)
        movq    %r9, 0x78(%rsp)
        movq    %r10, 0x80(%rsp)
        movq    %r11, 0x88(%rsp)
        movq    0x150(%rsp), %rsi
        movq    (%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x118(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x8(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x10(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x18(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x28(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %r8, 0xd0(%rsp)
        movq    %r9, 0xd8(%rsp)
        movq    %r10, 0xe0(%rsp)
        movq    %r11, 0xe8(%rsp)
        movq    0x30(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x10(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x18(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x20(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x28(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x48(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x50(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x30(%rsp)
        movq    %r15, 0x38(%rsp)
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    0x120(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x118(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x128(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x130(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x138(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x140(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x148(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x120(%rsp)
        movq    %r15, 0x128(%rsp)
        movq    %r8, 0x130(%rsp)
        movq    %r9, 0x138(%rsp)
        movq    %r10, 0x140(%rsp)
        movq    %r11, 0x148(%rsp)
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
        movq    0x30(%rsp), %rax
        subq    0x120(%rsp), %rax
        movq    0x38(%rsp), %rdx
        sbbq    0x128(%rsp), %rdx
        movq    0x40(%rsp), %r8
        sbbq    0x130(%rsp), %r8
        movq    0x48(%rsp), %r9
        sbbq    0x138(%rsp), %r9
        movq    0x50(%rsp), %r10
        sbbq    0x140(%rsp), %r10
        movq    0x58(%rsp), %r11
        sbbq    0x148(%rsp), %r11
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
        movq    0xf0(%rsp), %rbx
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x108(%rsp), %rax
        mulq     0x110(%rsp)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x100(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0xf8(%rsp), %rbx
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x110(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x100(%rsp), %rbx
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x108(%rsp), %rax
        mulq     0x118(%rsp)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x110(%rsp), %rax
        mulq     0x118(%rsp)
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
        movq    0xf0(%rsp), %rax
        mulq    %rax
        movq    %r8, 0x90(%rsp)
        movq    %rax, %r8
        movq    0xf8(%rsp), %rax
        movq    %rbp, 0x98(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x100(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x108(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x98(%rsp), %rax
        adcq    0x90(%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rsi
        movq    %rbx, 0x90(%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    0x90(%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rsi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rsi
        movq    %r14, 0x90(%rsp)
        movq    %r15, 0x98(%rsp)
        movq    %rcx, 0xa0(%rsp)
        movq    %rbx, 0xa8(%rsp)
        movq    %rbp, 0xb0(%rsp)
        movq    %rsi, 0xb8(%rsp)
        movq    0x30(%rsp), %rbx
        movq    0x38(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x48(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x58(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x48(%rsp), %rax
        mulq     0x50(%rsp)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x40(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x38(%rsp), %rbx
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x50(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x40(%rsp), %rbx
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x48(%rsp), %rax
        mulq     0x58(%rsp)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x50(%rsp), %rax
        mulq     0x58(%rsp)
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
        movq    0x30(%rsp), %rax
        mulq    %rax
        movq    %r8, (%rsp)
        movq    %rax, %r8
        movq    0x38(%rsp), %rax
        movq    %rbp, 0x8(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x40(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x48(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x8(%rsp), %rax
        adcq    (%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rsi
        movq    %rbx, (%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    (%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rsi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rsi
        movq    %r14, (%rsp)
        movq    %r15, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    %rbx, 0x18(%rsp)
        movq    %rbp, 0x20(%rsp)
        movq    %rsi, 0x28(%rsp)
        movq    0xc0(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0xc8(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0xd0(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0xd8(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0xe0(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0xe8(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %r8, 0xd0(%rsp)
        movq    %r9, 0xd8(%rsp)
        movq    %r10, 0xe0(%rsp)
        movq    %r11, 0xe8(%rsp)
        movq    0x60(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x68(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x70(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x78(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x80(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x88(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x60(%rsp)
        movq    %r15, 0x68(%rsp)
        movq    %r8, 0x70(%rsp)
        movq    %r9, 0x78(%rsp)
        movq    %r10, 0x80(%rsp)
        movq    %r11, 0x88(%rsp)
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
        movq    0x150(%rsp), %rsi
        movq    0x60(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x118(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x68(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x70(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x78(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x80(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x88(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xf0(%rsp)
        movq    %r15, 0xf8(%rsp)
        movq    %r8, 0x100(%rsp)
        movq    %r9, 0x108(%rsp)
        movq    %r10, 0x110(%rsp)
        movq    %r11, 0x118(%rsp)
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
        movq    0x120(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x128(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x130(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x138(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x140(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x148(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x90(%rsp)
        movq    %r15, 0x98(%rsp)
        movq    %r8, 0xa0(%rsp)
        movq    %r9, 0xa8(%rsp)
        movq    %r10, 0xb0(%rsp)
        movq    %r11, 0xb8(%rsp)
        movq    0x158(%rsp), %rcx
        movq    0x60(%rcx), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x118(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x68(%rcx), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x70(%rcx), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x78(%rcx), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x80(%rcx), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x88(%rcx), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xf0(%rsp)
        movq    %r15, 0xf8(%rsp)
        movq    %r8, 0x100(%rsp)
        movq    %r9, 0x108(%rsp)
        movq    %r10, 0x110(%rsp)
        movq    %r11, 0x118(%rsp)
        movq    0xc0(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x38(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x40(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x48(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x50(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x58(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0xc8(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0xd0(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0xd8(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0xe0(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0xe8(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %r8, 0xd0(%rsp)
        movq    %r9, 0xd8(%rsp)
        movq    %r10, 0xe0(%rsp)
        movq    %r11, 0xe8(%rsp)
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
        movq    0x158(%rsp), %rcx
        movq    0x60(%rcx), %r8
        movq    0x68(%rcx), %r9
        movq    0x70(%rcx), %r10
        movq    0x78(%rcx), %r11
        movq    0x80(%rcx), %rbx
        movq    0x88(%rcx), %rbp
        movq    %r8, %rax
        movq    %r9, %rdx
        orq     %r10, %rax
        orq     %r11, %rdx
        orq     %rbx, %rax
        orq     %rbp, %rdx
        orq     %rdx, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    0x150(%rsp), %rsi
        movq    0x60(%rsi), %r12
        movq    0x68(%rsi), %r13
        movq    0x70(%rsi), %r14
        movq    0x78(%rsi), %r15
        movq    0x80(%rsi), %rdx
        movq    0x88(%rsi), %rcx
        cmoveq  %r12, %r8
        cmoveq  %r13, %r9
        cmoveq  %r14, %r10
        cmoveq  %r15, %r11
        cmoveq  %rdx, %rbx
        cmoveq  %rcx, %rbp
        orq     %r13, %r12
        orq     %r15, %r14
        orq     %rcx, %rdx
        orq     %r14, %r12
        orq     %r12, %rdx
        negq    %rdx
        sbbq    %rdx, %rdx
        cmpq    %rdx, %rax
        cmoveq  0xf0(%rsp), %r8
        cmoveq  0xf8(%rsp), %r9
        cmoveq  0x100(%rsp), %r10
        cmoveq  0x108(%rsp), %r11
        cmoveq  0x110(%rsp), %rbx
        cmoveq  0x118(%rsp), %rbp
        movq    %r8, 0xf0(%rsp)
        movq    %r9, 0xf8(%rsp)
        movq    %r10, 0x100(%rsp)
        movq    %r11, 0x108(%rsp)
        movq    %rbx, 0x110(%rsp)
        movq    %rbp, 0x118(%rsp)
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        movq    (%rsp), %r8
        cmovbq  (%rsi), %r8
        cmova   (%rcx), %r8
        movq    0x8(%rsp), %r9
        cmovbq  0x8(%rsi), %r9
        cmova   0x8(%rcx), %r9
        movq    0x10(%rsp), %r10
        cmovbq  0x10(%rsi), %r10
        cmova   0x10(%rcx), %r10
        movq    0x18(%rsp), %r11
        cmovbq  0x18(%rsi), %r11
        cmova   0x18(%rcx), %r11
        movq    0x20(%rsp), %rbx
        cmovbq  0x20(%rsi), %rbx
        cmova   0x20(%rcx), %rbx
        movq    0x28(%rsp), %rbp
        cmovbq  0x28(%rsi), %rbp
        cmova   0x28(%rcx), %rbp
        movq    0xc0(%rsp), %r12
        cmovbq  0x30(%rsi), %r12
        cmova   0x30(%rcx), %r12
        movq    0xc8(%rsp), %r13
        cmovbq  0x38(%rsi), %r13
        cmova   0x38(%rcx), %r13
        movq    0xd0(%rsp), %r14
        cmovbq  0x40(%rsi), %r14
        cmova   0x40(%rcx), %r14
        movq    0xd8(%rsp), %r15
        cmovbq  0x48(%rsi), %r15
        cmova   0x48(%rcx), %r15
        movq    0xe0(%rsp), %rdx
        cmovbq  0x50(%rsi), %rdx
        cmova   0x50(%rcx), %rdx
        movq    0xe8(%rsp), %rax
        cmovbq  0x58(%rsi), %rax
        cmova   0x58(%rcx), %rax
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %rbx, 0x20(%rdi)
        movq    %rbp, 0x28(%rdi)
        movq    0xf0(%rsp), %r8
        movq    0xf8(%rsp), %r9
        movq    0x100(%rsp), %r10
        movq    0x108(%rsp), %r11
        movq    0x110(%rsp), %rbx
        movq    0x118(%rsp), %rbp
        movq    %r12, 0x30(%rdi)
        movq    %r13, 0x38(%rdi)
        movq    %r14, 0x40(%rdi)
        movq    %r15, 0x48(%rdi)
        movq    %rdx, 0x50(%rdi)
        movq    %rax, 0x58(%rdi)
        movq    %r8, 0x60(%rdi)
        movq    %r9, 0x68(%rdi)
        movq    %r10, 0x70(%rdi)
        movq    %r11, 0x78(%rdi)
        movq    %rbx, 0x80(%rdi)
        movq    %rbp, 0x88(%rdi)
        CFI_INC_RSP(352)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjdouble)

Lp384_montjscalarmul_alt_p384_montjdouble:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(344)
        movq    %rdi, 0x150(%rsp)
        movq    0x60(%rsi), %rbx
        movq    0x68(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x78(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x88(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x78(%rsi), %rax
        mulq     0x80(%rsi)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x70(%rsi), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x68(%rsi), %rbx
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x80(%rsi), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x70(%rsi), %rbx
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x78(%rsi), %rax
        mulq     0x88(%rsi)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x80(%rsi), %rax
        mulq     0x88(%rsi)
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
        movq    0x60(%rsi), %rax
        mulq    %rax
        movq    %r8, (%rsp)
        movq    %rax, %r8
        movq    0x68(%rsi), %rax
        movq    %rbp, 0x8(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x70(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x78(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x8(%rsp), %rax
        adcq    (%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rdi
        movq    %rbx, (%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    (%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rdi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rdi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rdi
        movq    %r14, (%rsp)
        movq    %r15, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    %rbx, 0x18(%rsp)
        movq    %rbp, 0x20(%rsp)
        movq    %rdi, 0x28(%rsp)
        movq    0x30(%rsi), %rbx
        movq    0x38(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x48(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x58(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x48(%rsi), %rax
        mulq     0x50(%rsi)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x40(%rsi), %rbx
        movq    0x30(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x38(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x38(%rsi), %rbx
        movq    0x48(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x50(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x58(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x50(%rsi), %rbx
        movq    0x30(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x40(%rsi), %rbx
        movq    0x48(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x50(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x58(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x48(%rsi), %rax
        mulq     0x58(%rsi)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x50(%rsi), %rax
        mulq     0x58(%rsi)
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
        movq    0x30(%rsi), %rax
        mulq    %rax
        movq    %r8, 0x30(%rsp)
        movq    %rax, %r8
        movq    0x38(%rsi), %rax
        movq    %rbp, 0x38(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x40(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x48(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x50(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x58(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x38(%rsp), %rax
        adcq    0x30(%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rdi
        movq    %rbx, 0x30(%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    0x30(%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rdi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rdi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rdi
        movq    %r14, 0x30(%rsp)
        movq    %r15, 0x38(%rsp)
        movq    %rcx, 0x40(%rsp)
        movq    %rbx, 0x48(%rsp)
        movq    %rbp, 0x50(%rsp)
        movq    %rdi, 0x58(%rsp)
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
        movl    $0x1, %ebx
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
        movq    0xc0(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x118(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0xc8(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0xd0(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0xd8(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0xe0(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0xe8(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x60(%rsp)
        movq    %r15, 0x68(%rsp)
        movq    %r8, 0x70(%rsp)
        movq    %r9, 0x78(%rsp)
        movq    %r10, 0x80(%rsp)
        movq    %r11, 0x88(%rsp)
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
        movabsq $0xffffffff00000001, %rbp
        addq    %rbp, %rax
        movl    $0xffffffff, %ebp
        adcq    %rbp, %rcx
        adcq    $0x1, %r8
        adcq    $0x0, %r9
        adcq    $0x0, %r10
        adcq    $0x0, %r11
        adcq    $0xffffffffffffffff, %rdx
        movl    $0x1, %ebx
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
        movq    0x60(%rsp), %rbx
        movq    0x68(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x78(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x88(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x78(%rsp), %rax
        mulq     0x80(%rsp)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x70(%rsp), %rbx
        movq    0x60(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x68(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x68(%rsp), %rbx
        movq    0x78(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x80(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x88(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x80(%rsp), %rbx
        movq    0x60(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x70(%rsp), %rbx
        movq    0x78(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x80(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x88(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x78(%rsp), %rax
        mulq     0x88(%rsp)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x80(%rsp), %rax
        mulq     0x88(%rsp)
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
        movq    0x60(%rsp), %rax
        mulq    %rax
        movq    %r8, 0x120(%rsp)
        movq    %rax, %r8
        movq    0x68(%rsp), %rax
        movq    %rbp, 0x128(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x70(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x78(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x80(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x88(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x128(%rsp), %rax
        adcq    0x120(%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rdi
        movq    %rbx, 0x120(%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    0x120(%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rdi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rdi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rdi
        movq    %r14, 0x120(%rsp)
        movq    %r15, 0x128(%rsp)
        movq    %rcx, 0x130(%rsp)
        movq    %rbx, 0x138(%rsp)
        movq    %rbp, 0x140(%rsp)
        movq    %rdi, 0x148(%rsp)
        movq    0x30(%rsp), %rbx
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
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rsp), %rbx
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
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rsp), %rbx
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
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x48(%rsp), %rbx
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
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x50(%rsp), %rbx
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
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rsp), %rbx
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
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x90(%rsp)
        movq    %r15, 0x98(%rsp)
        movq    %r8, 0xa0(%rsp)
        movq    %r9, 0xa8(%rsp)
        movq    %r10, 0xb0(%rsp)
        movq    %r11, 0xb8(%rsp)
        movq    0xf0(%rsp), %rbx
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x108(%rsp), %rax
        mulq     0x110(%rsp)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x100(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0xf8(%rsp), %rbx
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x110(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x100(%rsp), %rbx
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x108(%rsp), %rax
        mulq     0x118(%rsp)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x110(%rsp), %rax
        mulq     0x118(%rsp)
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
        movq    0xf0(%rsp), %rax
        mulq    %rax
        movq    %r8, 0xc0(%rsp)
        movq    %rax, %r8
        movq    0xf8(%rsp), %rax
        movq    %rbp, 0xc8(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x100(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x108(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    0xc8(%rsp), %rax
        adcq    0xc0(%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rdi
        movq    %rbx, 0xc0(%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    0xc0(%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rdi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rdi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rdi
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %rcx, 0xd0(%rsp)
        movq    %rbx, 0xd8(%rsp)
        movq    %rbp, 0xe0(%rsp)
        movq    %rdi, 0xe8(%rsp)
        movabsq $0xffffffff, %r9
        subq    0x120(%rsp), %r9
        movabsq $0xffffffff00000000, %r10
        sbbq    0x128(%rsp), %r10
        movq    $0xfffffffffffffffe, %r11
        sbbq    0x130(%rsp), %r11
        movq    $0xffffffffffffffff, %r12
        sbbq    0x138(%rsp), %r12
        movq    $0xffffffffffffffff, %r13
        sbbq    0x140(%rsp), %r13
        movq    $0xffffffffffffffff, %r14
        sbbq    0x148(%rsp), %r14
        movq    $0x9, %rcx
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
        movl    $0x1, %r14d
        mulq    %rcx
        addq    %rax, %r13
        adcq    %rdx, %r14
        movl    $0xc, %ecx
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
        movabsq $0xffffffff00000001, %rax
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
        movq    0x30(%rsp), %rbx
        movq    0x38(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x48(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x58(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x48(%rsp), %rax
        mulq     0x50(%rsp)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x40(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x38(%rsp), %rbx
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x50(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x40(%rsp), %rbx
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x48(%rsp), %rax
        mulq     0x58(%rsp)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x50(%rsp), %rax
        mulq     0x58(%rsp)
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
        movq    0x30(%rsp), %rax
        mulq    %rax
        movq    %r8, 0xc0(%rsp)
        movq    %rax, %r8
        movq    0x38(%rsp), %rax
        movq    %rbp, 0xc8(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x40(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x48(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    0xc8(%rsp), %rax
        adcq    0xc0(%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rdi
        movq    %rbx, 0xc0(%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    0xc0(%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rdi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rdi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rdi
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %rcx, 0xd0(%rsp)
        movq    %rbx, 0xd8(%rsp)
        movq    %rbp, 0xe0(%rsp)
        movq    %rdi, 0xe8(%rsp)
        movq    0x150(%rsp), %rdi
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
        movq    0x60(%rsp), %rbx
        movq    0x120(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x128(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x130(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x138(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x140(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x148(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x68(%rsp), %rbx
        movq    0x120(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x128(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x130(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x138(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x140(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x148(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x70(%rsp), %rbx
        movq    0x120(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x128(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x130(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x138(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x140(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x148(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x78(%rsp), %rbx
        movq    0x120(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x128(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x130(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x138(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x140(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x148(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x80(%rsp), %rbx
        movq    0x120(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x128(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x130(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x138(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x140(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x148(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x88(%rsp), %rbx
        movq    0x120(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x128(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x130(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x138(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x140(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x148(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xf0(%rsp)
        movq    %r15, 0xf8(%rsp)
        movq    %r8, 0x100(%rsp)
        movq    %r9, 0x108(%rsp)
        movq    %r10, 0x110(%rsp)
        movq    %r11, 0x118(%rsp)
        movq    0xb8(%rsp), %rcx
        movq    %rcx, %r13
        shrq    $0x3e, %rcx
        movq    0xb0(%rsp), %r12
        shldq   $0x2, %r12, %r13
        movq    0xa8(%rsp), %r11
        shldq   $0x2, %r11, %r12
        movq    0xa0(%rsp), %r10
        shldq   $0x2, %r10, %r11
        movq    0x98(%rsp), %r9
        shldq   $0x2, %r9, %r10
        movq    0x90(%rsp), %r8
        shldq   $0x2, %r8, %r9
        shlq    $0x2, %r8
        addq    $0x1, %rcx
        subq    0x120(%rsp), %r8
        sbbq    0x128(%rsp), %r9
        sbbq    0x130(%rsp), %r10
        sbbq    0x138(%rsp), %r11
        sbbq    0x140(%rsp), %r12
        sbbq    0x148(%rsp), %r13
        sbbq    $0x0, %rcx
        movabsq $0xffffffff00000001, %rax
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
        movabsq $0xffffffff, %r8
        subq    0xc0(%rsp), %r8
        movabsq $0xffffffff00000000, %r9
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
        shrq    $0x3d, %r14
        shldq   $0x3, %r12, %r13
        shldq   $0x3, %r11, %r12
        shldq   $0x3, %r10, %r11
        shldq   $0x3, %r9, %r10
        shldq   $0x3, %r8, %r9
        shlq    $0x3, %r8
        addq    $0x1, %r14
        movl    $0x3, %ecx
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
        movabsq $0xffffffff00000001, %rax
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
        CFI_INC_RSP(344)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjmixadd)

Lp384_montjscalarmul_alt_p384_montjmixadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(304)
        movq    %rsi, 0x120(%rsp)
        movq    %rdx, 0x128(%rsp)
        movq    0x60(%rsi), %rbx
        movq    0x68(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x78(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x88(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x78(%rsi), %rax
        mulq     0x80(%rsi)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x70(%rsi), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x68(%rsi), %rbx
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x80(%rsi), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x70(%rsi), %rbx
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x78(%rsi), %rax
        mulq     0x88(%rsi)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x80(%rsi), %rax
        mulq     0x88(%rsi)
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
        movq    0x60(%rsi), %rax
        mulq    %rax
        movq    %r8, (%rsp)
        movq    %rax, %r8
        movq    0x68(%rsi), %rax
        movq    %rbp, 0x8(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x70(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x78(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x80(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x88(%rsi), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x8(%rsp), %rax
        adcq    (%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rsi
        movq    %rbx, (%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    (%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rsi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rsi
        movq    %r14, (%rsp)
        movq    %r15, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    %rbx, 0x18(%rsp)
        movq    %rbp, 0x20(%rsp)
        movq    %rsi, 0x28(%rsp)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x30(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x68(%rsi), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x70(%rsi), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x78(%rsi), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x80(%rsi), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x88(%rsi), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x48(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x50(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rcx), %rbx
        movq    0x60(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x68(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x70(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x78(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x80(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x88(%rsi), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x30(%rsp)
        movq    %r15, 0x38(%rsp)
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    0x128(%rsp), %rcx
        movq    (%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x10(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x18(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x20(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x28(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x8(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x10(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x18(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x28(%rcx), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x60(%rsp)
        movq    %r15, 0x68(%rsp)
        movq    %r8, 0x70(%rsp)
        movq    %r9, 0x78(%rsp)
        movq    %r10, 0x80(%rsp)
        movq    %r11, 0x88(%rsp)
        movq    0x30(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x10(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x18(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x20(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x28(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x48(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x50(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rsp), %rbx
        movq    (%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x10(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x18(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x20(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x30(%rsp)
        movq    %r15, 0x38(%rsp)
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    0x120(%rsp), %rsi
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
        movq    0x120(%rsp), %rsi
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
        movq    0xf0(%rsp), %rbx
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x108(%rsp), %rax
        mulq     0x110(%rsp)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x100(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0xf8(%rsp), %rbx
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x110(%rsp), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x100(%rsp), %rbx
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x108(%rsp), %rax
        mulq     0x118(%rsp)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x110(%rsp), %rax
        mulq     0x118(%rsp)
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
        movq    0xf0(%rsp), %rax
        mulq    %rax
        movq    %r8, 0x90(%rsp)
        movq    %rax, %r8
        movq    0xf8(%rsp), %rax
        movq    %rbp, 0x98(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x100(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x108(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x110(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x118(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x98(%rsp), %rax
        adcq    0x90(%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rsi
        movq    %rbx, 0x90(%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    0x90(%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rsi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rsi
        movq    %r14, 0x90(%rsp)
        movq    %r15, 0x98(%rsp)
        movq    %rcx, 0xa0(%rsp)
        movq    %rbx, 0xa8(%rsp)
        movq    %rbp, 0xb0(%rsp)
        movq    %rsi, 0xb8(%rsp)
        movq    0x30(%rsp), %rbx
        movq    0x38(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x48(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x58(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x48(%rsp), %rax
        mulq     0x50(%rsp)
        movq    %rax, %r15
        movq    %rdx, %rcx
        movq    0x40(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbp, %rbp
        movq    0x38(%rsp), %rbx
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %rcx
        movq    0x50(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x40(%rsp), %rbx
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %rbp, %rdx
        addq    %rax, %r15
        adcq    %rdx, %rcx
        sbbq    %rbp, %rbp
        xorl    %ebx, %ebx
        movq    0x48(%rsp), %rax
        mulq     0x58(%rsp)
        subq    %rbp, %rdx
        xorl    %ebp, %ebp
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        movq    0x50(%rsp), %rax
        mulq     0x58(%rsp)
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
        movq    0x30(%rsp), %rax
        mulq    %rax
        movq    %r8, (%rsp)
        movq    %rax, %r8
        movq    0x38(%rsp), %rax
        movq    %rbp, 0x8(%rsp)
        addq    %rdx, %r9
        sbbq    %rbp, %rbp
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbp, %rbp
        movq    0x40(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbp, %rbp
        movq    0x48(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %rbp, %rbp
        movq    0x50(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    %rax, %rcx
        adcq    %rdx, %rbx
        sbbq    %rbp, %rbp
        movq    0x58(%rsp), %rax
        mulq    %rax
        negq    %rbp
        adcq    0x8(%rsp), %rax
        adcq    (%rsp), %rdx
        movq    %rax, %rbp
        movq    %rdx, %rsi
        movq    %rbx, (%rsp)
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r8
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r8, %r9
        sbbq    %rdx, %r10
        sbbq    %rax, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rbx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r9
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r9, %r10
        sbbq    %rdx, %r11
        sbbq    %rax, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rbx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r10
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r10, %r11
        sbbq    %rdx, %r12
        sbbq    %rax, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rbx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r11
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r11, %r12
        sbbq    %rdx, %r13
        sbbq    %rax, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rbx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r12
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r12, %r13
        sbbq    %rdx, %r8
        sbbq    %rax, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rbx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %rax, %r13
        movl    $0x0, %eax
        adcq    %rbx, %rdx
        adcl    %eax, %eax
        subq    %r13, %r8
        sbbq    %rdx, %r9
        sbbq    %rax, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rbx, %r13
        sbbq    $0x0, %r13
        movq    (%rsp), %rbx
        addq    %r8, %r14
        adcq    %r9, %r15
        adcq    %r10, %rcx
        adcq    %r11, %rbx
        adcq    %r12, %rbp
        adcq    %r13, %rsi
        movl    $0x0, %r8d
        adcq    %r8, %r8
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %r9d
        adcq    %r15, %r9
        movl    $0x1, %r10d
        adcq    %rcx, %r10
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %r8
        cmovneq %rax, %r14
        cmovneq %r9, %r15
        cmovneq %r10, %rcx
        cmovneq %r11, %rbx
        cmovneq %r12, %rbp
        cmovneq %r13, %rsi
        movq    %r14, (%rsp)
        movq    %r15, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    %rbx, 0x18(%rsp)
        movq    %rbp, 0x20(%rsp)
        movq    %rsi, 0x28(%rsp)
        movq    0x120(%rsp), %rsi
        movq    (%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x8(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x10(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x18(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x28(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %r8, 0xd0(%rsp)
        movq    %r9, 0xd8(%rsp)
        movq    %r10, 0xe0(%rsp)
        movq    %r11, 0xe8(%rsp)
        movq    0x60(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x68(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x70(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x78(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x80(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x88(%rsp), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x60(%rsp)
        movq    %r15, 0x68(%rsp)
        movq    %r8, 0x70(%rsp)
        movq    %r9, 0x78(%rsp)
        movq    %r10, 0x80(%rsp)
        movq    %r11, 0x88(%rsp)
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
        movq    0x120(%rsp), %rsi
        movq    0x60(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x118(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x68(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x70(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x78(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x80(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x88(%rsi), %rbx
        movq    0xf0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0xf8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x100(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x108(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x110(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x118(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xf0(%rsp)
        movq    %r15, 0xf8(%rsp)
        movq    %r8, 0x100(%rsp)
        movq    %r9, 0x108(%rsp)
        movq    %r10, 0x110(%rsp)
        movq    %r11, 0x118(%rsp)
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
        movq    0x120(%rsp), %rsi
        movq    0x30(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0x48(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0x50(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rsi), %rbx
        movq    0x90(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x98(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0x90(%rsp)
        movq    %r15, 0x98(%rsp)
        movq    %r8, 0xa0(%rsp)
        movq    %r9, 0xa8(%rsp)
        movq    %r10, 0xb0(%rsp)
        movq    %r11, 0xb8(%rsp)
        movq    0xc0(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x38(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x40(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x48(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x50(%rsp), %rax
        mulq    %rbx
        xorl    %r13d, %r13d
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x58(%rsp), %rax
        mulq    %rbx
        xorl    %r14d, %r14d
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
        movq    0xc8(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r8, %r8
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r8, %r8
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r8, %r8
        negq    %r8
        movq    %r9, %rbx
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
        movq    0xd0(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r9, %r9
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r9, %r9
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r9, %r9
        negq    %r9
        movq    %r10, %rbx
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
        movq    0xd8(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r10, %r10
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r10, %r10
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r10, %r10
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r10, %r10
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r10, %r10
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r10, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r10, %r10
        negq    %r10
        movq    %r11, %rbx
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
        movq    0xe0(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r11, %r11
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r11, %r11
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r11, %r11
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r11, %r11
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r11, %r11
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r11, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r11, %r11
        negq    %r11
        movq    %r12, %rbx
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
        movq    0xe8(%rsp), %rbx
        movq    0x30(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r12, %r12
        movq    0x38(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        sbbq    %r12, %r12
        movq    0x40(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        sbbq    %r12, %r12
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %r12, %r12
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r12, %r12
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r12, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r12, %r12
        negq    %r12
        movq    %r13, %rbx
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %r8, 0xd0(%rsp)
        movq    %r9, 0xd8(%rsp)
        movq    %r10, 0xe0(%rsp)
        movq    %r11, 0xe8(%rsp)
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
        cmoveq  %rax, %r8
        movq    0x8(%rcx), %rax
        movq    0x8(%rsp), %r9
        cmoveq  %rax, %r9
        movq    0x10(%rcx), %rax
        movq    0x10(%rsp), %r10
        cmoveq  %rax, %r10
        movq    0x18(%rcx), %rax
        movq    0x18(%rsp), %r11
        cmoveq  %rax, %r11
        movq    0x20(%rcx), %rax
        movq    0x20(%rsp), %rbx
        cmoveq  %rax, %rbx
        movq    0x28(%rcx), %rax
        movq    0x28(%rsp), %rbp
        cmoveq  %rax, %rbp
        movq    0x30(%rcx), %rax
        movq    0xc0(%rsp), %r12
        cmoveq  %rax, %r12
        movq    0x38(%rcx), %rax
        movq    0xc8(%rsp), %r13
        cmoveq  %rax, %r13
        movq    0x40(%rcx), %rax
        movq    0xd0(%rsp), %r14
        cmoveq  %rax, %r14
        movq    0x48(%rcx), %rax
        movq    0xd8(%rsp), %r15
        cmoveq  %rax, %r15
        movq    0x50(%rcx), %rax
        movq    0xe0(%rsp), %rdx
        cmoveq  %rax, %rdx
        movq    0x58(%rcx), %rax
        movq    0xe8(%rsp), %rcx
        cmoveq  %rax, %rcx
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
        movabsq $0xffffffff00000001, %rax
        cmoveq  %rax, %r8
        movl    $0xffffffff, %eax
        cmoveq  %rax, %r9
        movq    $0x1, %rax
        cmoveq  %rax, %r10
        movl    $0x0, %eax
        cmoveq  %rax, %r11
        cmoveq  %rax, %rbx
        cmoveq  %rax, %rbp
        movq    %r8, 0x60(%rdi)
        movq    %r9, 0x68(%rdi)
        movq    %r10, 0x70(%rdi)
        movq    %r11, 0x78(%rdi)
        movq    %rbx, 0x80(%rdi)
        movq    %rbp, 0x88(%rdi)
        CFI_INC_RSP(304)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montinv_p384)

Lp384_montjscalarmul_alt_bignum_montinv_p384:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(336)
        movq    %rdi, 0x140(%rsp)
        movl    $0xffffffff, %eax
        movq    %rax, (%rsp)
        movq    %rax, %rbx
        notq    %rbx
        movq    %rbx, 0x8(%rsp)
        xorl    %ebp, %ebp
        leaq    -0x2(%rbp), %rcx
        movq    %rcx, 0x10(%rsp)
        leaq    -0x1(%rbp), %rdx
        movq    %rdx, 0x18(%rsp)
        movq    %rdx, 0x20(%rsp)
        movq    %rdx, 0x28(%rsp)
        movq    %rbp, 0x30(%rsp)
        movq    (%rsi), %r8
        subq    %rax, %r8
        movq    0x8(%rsi), %r9
        sbbq    %rbx, %r9
        movq    0x10(%rsi), %r10
        sbbq    %rcx, %r10
        movq    0x18(%rsi), %r11
        sbbq    %rdx, %r11
        movq    0x20(%rsi), %r12
        sbbq    %rdx, %r12
        movq    0x28(%rsi), %r13
        sbbq    %rdx, %r13
        cmovbq  (%rsi), %r8
        cmovbq  0x8(%rsi), %r9
        cmovbq  0x10(%rsi), %r10
        cmovbq  0x18(%rsi), %r11
        cmovbq  0x20(%rsi), %r12
        cmovbq  0x28(%rsi), %r13
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %rbp, 0x70(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x80(%rsp)
        movq    %rax, 0x88(%rsp)
        movq    %rax, 0x90(%rsp)
        movq    %rax, 0x98(%rsp)
        movq    %rax, 0xa0(%rsp)
        movq    %rax, 0xa8(%rsp)
        movq    %rax, 0xc0(%rsp)
        movabsq $0xfffff00000000800, %rcx
        movq    %rcx, 0xc8(%rsp)
        movabsq $0x1000000007ff, %rdx
        movq    %rdx, 0xd0(%rsp)
        btr     $0xb, %rcx
        movq    %rcx, 0xd8(%rsp)
        movq    %rdx, 0xe0(%rsp)
        bts     $0xb, %rax
        movq    %rax, 0xe8(%rsp)
        movq    $0xf,  0x110(%rsp)
        movq    $0x1,  0x118(%rsp)
        jmp     Lp384_montjscalarmul_alt_inv_midloop
Lp384_montjscalarmul_alt_inv_loop:
        movq    %r8, %r9
        sarq    $0x3f, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        movq    %r10, %r11
        sarq    $0x3f, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        movq    %r12, %r13
        sarq    $0x3f, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        movq    %r14, %r15
        sarq    $0x3f, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %rdi
        andq    %r11, %rdi
        addq    %rax, %rdi
        movq    %rdi, 0x100(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi, 0x108(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x40(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    (%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x40(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        xorl    %ecx, %ecx
        movq    0x8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x48(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, (%rsp)
        xorl    %edi, %edi
        movq    0x8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x48(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x40(%rsp)
        xorl    %esi, %esi
        movq    0x10(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x50(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rcx, %rbx
        movq    %rbx, 0x8(%rsp)
        xorl    %ebx, %ebx
        movq    0x10(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x50(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x48(%rsp)
        xorl    %ebp, %ebp
        movq    0x18(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x58(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $0x3b, %rsi, %rcx
        movq    %rcx, 0x10(%rsp)
        xorl    %ecx, %ecx
        movq    0x18(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x58(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, 0x50(%rsp)
        xorl    %edi, %edi
        movq    0x20(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x60(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x18(%rsp)
        xorl    %esi, %esi
        movq    0x20(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x60(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rcx, %rbx
        movq    %rbx, 0x58(%rsp)
        movq    0x28(%rsp), %rax
        xorq    %r9, %rax
        movq    0x30(%rsp), %rbx
        xorq    %r9, %rbx
        andq    %r8, %rbx
        negq    %rbx
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x68(%rsp), %rax
        xorq    %r11, %rax
        movq    0x70(%rsp), %rdx
        xorq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbx
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x20(%rsp)
        shrdq   $0x3b, %rbx, %rdi
        sarq    $0x3b, %rbx
        movq    0x28(%rsp), %rax
        movq    %rdi, 0x28(%rsp)
        movq    0x30(%rsp), %rdi
        movq    %rbx, 0x30(%rsp)
        xorq    %r13, %rax
        xorq    %r13, %rdi
        andq    %r12, %rdi
        negq    %rdi
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rdi
        movq    0x68(%rsp), %rax
        xorq    %r15, %rax
        movq    0x70(%rsp), %rdx
        xorq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rdi
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rsi, %rcx
        movq    %rcx, 0x60(%rsp)
        shrdq   $0x3b, %rdi, %rsi
        movq    %rsi, 0x68(%rsp)
        sarq    $0x3b, %rdi
        movq    %rdi, 0x70(%rsp)
        movq    0x100(%rsp), %rbx
        movq    0x108(%rsp), %rbp
        xorl    %ecx, %ecx
        movq    0x80(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xc0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x80(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x80(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xc0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xc0(%rsp)
        xorl    %ebx, %ebx
        movq    0x88(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xc8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x88(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x88(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xc8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xc8(%rsp)
        xorl    %ecx, %ecx
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xd0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x90(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x90(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xd0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xd0(%rsp)
        xorl    %ebx, %ebx
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x98(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x98(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xd8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xd8(%rsp)
        xorl    %ecx, %ecx
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0xa0(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0xa0(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xe0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xe0(%rsp)
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rbx
        andq    %r8, %rbx
        negq    %rbx
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbx
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rbx, %rdx
        movq    0xa8(%rsp), %rax
        movq    %rcx, 0xa8(%rsp)
        movq    %rdx, 0xb0(%rsp)
        xorq    %r13, %rax
        movq    %r13, %rcx
        andq    %r12, %rcx
        negq    %rcx
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rcx
        movq    0xe8(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rcx
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rcx, %rdx
        movq    %rsi, 0xe8(%rsp)
        movq    %rdx, 0xf0(%rsp)
        movabsq $0xe000000000000000, %r8
        xorl    %eax, %eax
        addq    0x80(%rsp), %r8
        movq    $0x1fffffff, %r9
        leaq    -0x1(%rax), %rax
        adcq    0x88(%rsp), %r9
        movabsq $0xdfffffffe0000000, %r10
        adcq    0x90(%rsp), %r10
        movq    0x98(%rsp), %r11
        adcq    %rax, %r11
        movq    0xa0(%rsp), %r12
        adcq    %rax, %r12
        movq    0xa8(%rsp), %r13
        adcq    %rax, %r13
        movabsq $0x1fffffffffffffff, %r14
        adcq    0xb0(%rsp), %r14
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    %rax, %rax
        addq    %rbx, %r14
        adcq    $0x0, %rax
        negq    %rax
        movabsq $0xffffffff, %rbx
        andq    %rax, %rbx
        movabsq $0xffffffff00000000, %rcx
        andq    %rax, %rcx
        movq    $0xfffffffffffffffe, %rdx
        andq    %rax, %rdx
        subq    %rbx, %r9
        movq    %r9, 0x80(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0x88(%rsp)
        sbbq    %rdx, %r11
        movq    %r11, 0x90(%rsp)
        sbbq    %rax, %r12
        movq    %r12, 0x98(%rsp)
        sbbq    %rax, %r13
        movq    %r13, 0xa0(%rsp)
        sbbq    %rax, %r14
        movq    %r14, 0xa8(%rsp)
        movabsq $0xe000000000000000, %r8
        xorl    %eax, %eax
        addq    0xc0(%rsp), %r8
        movq    $0x1fffffff, %r9
        leaq    -0x1(%rax), %rax
        adcq    0xc8(%rsp), %r9
        movabsq $0xdfffffffe0000000, %r10
        adcq    0xd0(%rsp), %r10
        movq    0xd8(%rsp), %r11
        adcq    %rax, %r11
        movq    0xe0(%rsp), %r12
        adcq    %rax, %r12
        movq    0xe8(%rsp), %r13
        adcq    %rax, %r13
        movabsq $0x1fffffffffffffff, %r14
        adcq    0xf0(%rsp), %r14
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    %rax, %rax
        addq    %rbx, %r14
        adcq    $0x0, %rax
        negq    %rax
        movabsq $0xffffffff, %rbx
        andq    %rax, %rbx
        movabsq $0xffffffff00000000, %rcx
        andq    %rax, %rcx
        movq    $0xfffffffffffffffe, %rdx
        andq    %rax, %rdx
        subq    %rbx, %r9
        movq    %r9, 0xc0(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0xc8(%rsp)
        sbbq    %rdx, %r11
        movq    %r11, 0xd0(%rsp)
        sbbq    %rax, %r12
        movq    %r12, 0xd8(%rsp)
        sbbq    %rax, %r13
        movq    %r13, 0xe0(%rsp)
        sbbq    %rax, %r14
        movq    %r14, 0xe8(%rsp)
Lp384_montjscalarmul_alt_inv_midloop:
        movq    0x118(%rsp), %rsi
        movq    (%rsp), %rdx
        movq    0x40(%rsp), %rcx
        movq    %rdx, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    $0xfffffffffffffffe, %rax
        xorl    %ebp, %ebp
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %rdx
        leaq    (%rcx,%rax), %rdi
        shlq    $0x16, %rdx
        shlq    $0x16, %rdi
        sarq    $0x2b, %rdx
        sarq    $0x2b, %rdi
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %rbx
        leaq    (%rcx,%rax), %rcx
        sarq    $0x2a, %rbx
        sarq    $0x2a, %rcx
        movq    %rdx, 0x120(%rsp)
        movq    %rbx, 0x128(%rsp)
        movq    %rdi, 0x130(%rsp)
        movq    %rcx, 0x138(%rsp)
        movq    (%rsp), %r12
        imulq   %r12, %rdi
        imulq   %rdx, %r12
        movq    0x40(%rsp), %r13
        imulq   %r13, %rbx
        imulq   %rcx, %r13
        addq    %rbx, %r12
        addq    %rdi, %r13
        sarq    $0x14, %r12
        sarq    $0x14, %r13
        movq    %r12, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        movq    %r13, %rcx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    $0xfffffffffffffffe, %rax
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %r8
        leaq    (%rcx,%rax), %r10
        shlq    $0x16, %r8
        shlq    $0x16, %r10
        sarq    $0x2b, %r8
        sarq    $0x2b, %r10
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %r15
        leaq    (%rcx,%rax), %r11
        sarq    $0x2a, %r15
        sarq    $0x2a, %r11
        movq    %r13, %rbx
        movq    %r12, %rcx
        imulq   %r8, %r12
        imulq   %r15, %rbx
        addq    %rbx, %r12
        imulq   %r11, %r13
        imulq   %r10, %rcx
        addq    %rcx, %r13
        sarq    $0x14, %r12
        sarq    $0x14, %r13
        movq    %r12, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        movq    %r13, %rcx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    0x120(%rsp), %rax
        imulq   %r8, %rax
        movq    0x130(%rsp), %rdx
        imulq   %r15, %rdx
        imulq   0x128(%rsp), %r8
        imulq   0x138(%rsp), %r15
        addq    %r8, %r15
        leaq    (%rax,%rdx), %r9
        movq    0x120(%rsp), %rax
        imulq   %r10, %rax
        movq    0x130(%rsp), %rdx
        imulq   %r11, %rdx
        imulq   0x128(%rsp), %r10
        imulq   0x138(%rsp), %r11
        addq    %r10, %r11
        leaq    (%rax,%rdx), %r13
        movq    $0xfffffffffffffffe, %rax
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %r8
        leaq    (%rcx,%rax), %r12
        shlq    $0x15, %r8
        shlq    $0x15, %r12
        sarq    $0x2b, %r8
        sarq    $0x2b, %r12
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %r10
        leaq    (%rcx,%rax), %r14
        sarq    $0x2b, %r10
        sarq    $0x2b, %r14
        movq    %r9, %rax
        imulq   %r8, %rax
        movq    %r13, %rdx
        imulq   %r10, %rdx
        imulq   %r15, %r8
        imulq   %r11, %r10
        addq    %r8, %r10
        leaq    (%rax,%rdx), %r8
        movq    %r9, %rax
        imulq   %r12, %rax
        movq    %r13, %rdx
        imulq   %r14, %rdx
        imulq   %r15, %r12
        imulq   %r11, %r14
        addq    %r12, %r14
        leaq    (%rax,%rdx), %r12
        movq    %rsi, 0x118(%rsp)
        decq     0x110(%rsp)
        jne     Lp384_montjscalarmul_alt_inv_loop
        movq    (%rsp), %rax
        movq    0x40(%rsp), %rcx
        imulq   %r8, %rax
        imulq   %r10, %rcx
        addq    %rcx, %rax
        sarq    $0x3f, %rax
        movq    %r8, %r9
        sarq    $0x3f, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        xorq    %rax, %r9
        movq    %r10, %r11
        sarq    $0x3f, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        xorq    %rax, %r11
        movq    %r12, %r13
        sarq    $0x3f, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        xorq    %rax, %r13
        movq    %r14, %r15
        sarq    $0x3f, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        xorq    %rax, %r15
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %r12
        andq    %r11, %r12
        addq    %rax, %r12
        xorl    %r13d, %r13d
        movq    0x80(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xc0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r12
        movq    %r12, 0x80(%rsp)
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movq    0x88(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    0xc8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r13
        movq    %r13, 0x88(%rsp)
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0xd0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0x90(%rsp)
        adcq    %rdx, %r15
        xorl    %r14d, %r14d
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0x98(%rsp)
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0xa0(%rsp)
        adcq    %rdx, %r15
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r9
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0xa8(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb0(%rsp)
        movabsq $0xe000000000000000, %r8
        xorl    %eax, %eax
        addq    0x80(%rsp), %r8
        movq    $0x1fffffff, %r9
        leaq    -0x1(%rax), %rax
        adcq    0x88(%rsp), %r9
        movabsq $0xdfffffffe0000000, %r10
        adcq    0x90(%rsp), %r10
        movq    0x98(%rsp), %r11
        adcq    %rax, %r11
        movq    0xa0(%rsp), %r12
        adcq    %rax, %r12
        movq    0xa8(%rsp), %r13
        adcq    %rax, %r13
        movabsq $0x1fffffffffffffff, %r14
        adcq    0xb0(%rsp), %r14
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    %rax, %rax
        addq    %rbx, %r14
        adcq    $0x0, %rax
        negq    %rax
        movabsq $0xffffffff, %rbx
        andq    %rax, %rbx
        movabsq $0xffffffff00000000, %rcx
        andq    %rax, %rcx
        movq    $0xfffffffffffffffe, %rdx
        andq    %rax, %rdx
        subq    %rbx, %r9
        movq    %r9, 0x80(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0x88(%rsp)
        sbbq    %rdx, %r11
        movq    %r11, 0x90(%rsp)
        sbbq    %rax, %r12
        movq    %r12, 0x98(%rsp)
        sbbq    %rax, %r13
        movq    %r13, 0xa0(%rsp)
        sbbq    %rax, %r14
        movq    %r14, 0xa8(%rsp)
        movl    $0xffffffff, %eax
        movq    %rax, %rbx
        notq    %rbx
        xorl    %ebp, %ebp
        leaq    -0x2(%rbp), %rcx
        leaq    -0x1(%rbp), %rdx
        movq    0x80(%rsp), %r8
        subq    %rax, %r8
        movq    0x88(%rsp), %r9
        sbbq    %rbx, %r9
        movq    0x90(%rsp), %r10
        sbbq    %rcx, %r10
        movq    0x98(%rsp), %r11
        sbbq    %rdx, %r11
        movq    0xa0(%rsp), %r12
        sbbq    %rdx, %r12
        movq    0xa8(%rsp), %r13
        sbbq    %rdx, %r13
        cmovbq  0x80(%rsp), %r8
        cmovbq  0x88(%rsp), %r9
        cmovbq  0x90(%rsp), %r10
        cmovbq  0x98(%rsp), %r11
        cmovbq  0xa0(%rsp), %r12
        cmovbq  0xa8(%rsp), %r13
        movq    0x140(%rsp), %rdi
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        CFI_INC_RSP(336)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montinv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montmul_p384)

Lp384_montjscalarmul_alt_bignum_montmul_p384:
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
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rbx
        addq    %rbx, %r14
        adcq    $0x0, %r15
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
        shlq    $0x20, %rbx
        addq    %r9, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r9
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r9, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rbx
        addq    %rbx, %r15
        adcq    $0x0, %r8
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
        shlq    $0x20, %rbx
        addq    %r10, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r10
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r10, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rdx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rbx
        addq    %rbx, %r8
        adcq    $0x0, %r9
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
        shlq    $0x20, %rbx
        addq    %r11, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r11
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r11, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rdx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rbx
        addq    %rbx, %r9
        adcq    $0x0, %r10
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
        shlq    $0x20, %rbx
        addq    %r12, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r12
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r12, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rdx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rbx
        addq    %rbx, %r10
        adcq    $0x0, %r11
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
        shlq    $0x20, %rbx
        addq    %r13, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r13
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r13, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rdx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rbx
        addq    %rbx, %r11
        adcq    $0x0, %r12
        xorl    %edx, %edx
        xorl    %ebp, %ebp
        xorl    %r13d, %r13d
        movabsq $0xffffffff00000001, %rax
        addq    %r14, %rax
        movl    $0xffffffff, %ebx
        adcq    %r15, %rbx
        movl    $0x1, %ecx
        adcq    %r8, %rcx
        adcq    %r9, %rdx
        adcq    %r10, %rbp
        adcq    %r11, %r13
        adcq    $0x0, %r12
        cmovneq %rax, %r14
        cmovneq %rbx, %r15
        cmovneq %rcx, %r8
        cmovneq %rdx, %r9
        cmovneq %rbp, %r10
        cmovneq %r13, %r11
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montmul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
