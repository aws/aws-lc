// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for P-521
// Input scalar[9], point[27]; output res[27]
//
// extern void p521_jscalarmul_alt
//   (uint64_t res[static 27],
//    const uint64_t scalar[static 9],
//    const uint64_t point[static 27]);
//
// This function is a variant of its affine point version p521_scalarmul.
// Here, input and output points are assumed to be in Jacobian form with
// a triple (x,y,z) representing the affine point (x/z^2,y/z^3) when
// z is nonzero or the point at infinity (group identity) if z = 0.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-521, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_521) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmul_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmul_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmul_alt)


        .text
        .balign 32

// Size of individual field elements

#define NUMSIZE 72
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
// products of the z coordinates, then in the space of "tabent", which is
// not otherwise in use at that point, the running inverse, the inverse of
// the current z coordinate and its square or cube.

#define PRODZ (55*NUMSIZE)
#define INVP (4*NUMSIZE)
#define INVZ (5*NUMSIZE)
#define INVZN (6*NUMSIZE)

#define res (69*NUMSIZE)(%rsp)

#define NSPACE 70*NUMSIZE

// Avoid using .rep for the sake of the BoringSSL/AWS-LC delocator,
// which doesn't accept repetitions, assembler macros etc.

#define selectblock(I,C)                                        \
        cmpq    $I, %rdi ;                                         \
        cmovzq  TAB+JACSIZE*(I-1)+C*NUMSIZE(%rsp), %rax ;         \
        cmovzq  TAB+JACSIZE*(I-1)+8+C*NUMSIZE(%rsp), %rbx ;       \
        cmovzq  TAB+JACSIZE*(I-1)+16+C*NUMSIZE(%rsp), %rcx ;      \
        cmovzq  TAB+JACSIZE*(I-1)+24+C*NUMSIZE(%rsp), %rdx ;      \
        cmovzq  TAB+JACSIZE*(I-1)+32+C*NUMSIZE(%rsp), %r8 ;       \
        cmovzq  TAB+JACSIZE*(I-1)+40+C*NUMSIZE(%rsp), %r9 ;       \
        cmovzq  TAB+JACSIZE*(I-1)+48+C*NUMSIZE(%rsp), %r10 ;      \
        cmovzq  TAB+JACSIZE*(I-1)+56+C*NUMSIZE(%rsp), %r11 ;      \
        cmovzq  TAB+JACSIZE*(I-1)+64+C*NUMSIZE(%rsp), %r12

S2N_BN_SYMBOL(p521_jscalarmul_alt):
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
        CFI_CALL(Lp521_jscalarmul_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmul_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_standard)

Lp521_jscalarmul_alt_standard:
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

// Reduce the input scalar mod n_521 and store it to "scalarb".

        movq    %rdx, %rbx
        leaq    SCALARB(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_bignum_mod_n521_9)

// Set the tab[0] table entry to the input point = 1 * P, but also
// reduce all coordinates modulo p. In principle we assume reduction
// as a precondition, but this reduces the scope for surprise, e.g.
// making sure that any input with z = 0 is treated as zero, even
// if the other coordinates are not in fact reduced.

        leaq    TAB(%rsp), %rdi
        movq    %rbx, %rsi
        CFI_CALL(Lp521_jscalarmul_alt_bignum_mod_p521_9)

        leaq    TAB+NUMSIZE(%rsp), %rdi
        leaq    NUMSIZE(%rbx), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_bignum_mod_p521_9)

        leaq    TAB+2*NUMSIZE(%rsp), %rdi
        leaq    2*NUMSIZE(%rbx), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_bignum_mod_p521_9)

// If bit 520 of the scalar is set, then negate the scalar mod n_521,
// i.e. do scalar |-> n_521 - scalar, and also the point to compensate
// by negating its y coordinate. This further step is not needed by
// the indexing scheme (the top window is only a couple of bits either
// way), but is convenient to exclude a problem with the specific value
// scalar = n_521 - 18, where the last Jacobian addition is of the form
// (n_521 - 9) * P + -(9 * P) and hence is a degenerate doubling case.

        xorl    %eax, %eax
        notq    %rax
        movq    $0xbb6fb71e91386409, %r8
        subq    SCALARB(%rsp), %r8
        movq    $0x3bb5c9b8899c47ae, %r9
        sbbq    SCALARB+8(%rsp), %r9
        movq    $0x7fcc0148f709a5d0, %r10
        sbbq    SCALARB+16(%rsp), %r10
        movq    $0x51868783bf2f966b, %r11
        sbbq    SCALARB+24(%rsp), %r11
        leaq    -5(%rax), %r12
        sbbq    SCALARB+32(%rsp), %r12
        movq    %rax, %r13
        sbbq    SCALARB+40(%rsp), %r13
        movq    %rax, %r14
        sbbq    SCALARB+48(%rsp), %r14
        movq    %rax, %r15
        sbbq    SCALARB+56(%rsp), %r15
        movq    $0x1ff, %rax
        movq    SCALARB+64(%rsp), %rcx
        sbbq    %rcx, %rax

        btq     $8, %rcx
        sbbq    %rcx, %rcx

        cmovncq SCALARB(%rsp), %r8
        cmovncq SCALARB+8(%rsp), %r9
        cmovncq SCALARB+16(%rsp), %r10
        cmovncq SCALARB+24(%rsp), %r11
        cmovncq SCALARB+32(%rsp), %r12
        cmovncq SCALARB+40(%rsp), %r13
        cmovncq SCALARB+48(%rsp), %r14
        cmovncq SCALARB+56(%rsp), %r15
        cmovncq SCALARB+64(%rsp), %rax

        movq    %r8, SCALARB(%rsp)
        movq    %r9, SCALARB+8(%rsp)
        movq    %r10, SCALARB+16(%rsp)
        movq    %r11, SCALARB+24(%rsp)
        movq    %r12, SCALARB+32(%rsp)
        movq    %r13, SCALARB+40(%rsp)
        movq    %r14, SCALARB+48(%rsp)
        movq    %r15, SCALARB+56(%rsp)
        movq    %rax, SCALARB+64(%rsp)

        movq    TAB+NUMSIZE(%rsp), %r8
        movq    TAB+NUMSIZE+8(%rsp), %r9
        movq    TAB+NUMSIZE+16(%rsp), %r10
        movq    TAB+NUMSIZE+24(%rsp), %r11
        movq    TAB+NUMSIZE+32(%rsp), %r12
        movq    TAB+NUMSIZE+40(%rsp), %r13
        movq    TAB+NUMSIZE+48(%rsp), %r14
        movq    TAB+NUMSIZE+56(%rsp), %r15
        movq    TAB+NUMSIZE+64(%rsp), %rax

        movq    %r8, %rbx
        movq    %r12, %rbp
        orq     %r9, %rbx
        orq     %r13, %rbp
        orq     %r10, %rbx
        orq     %r14, %rbp
        orq     %r11, %rbx
        orq     %r15, %rbp
        orq     %rbp, %rbx
        orq     %rax, %rbx
        cmovzq  %rbx, %rcx

        xorq    %rcx, %r8
        xorq    %rcx, %r9
        xorq    %rcx, %r10
        xorq    %rcx, %r11
        xorq    %rcx, %r12
        xorq    %rcx, %r13
        xorq    %rcx, %r14
        xorq    %rcx, %r15
        andq    $0x1FF, %rcx
        xorq    %rcx, %rax

        movq    %r8, TAB+NUMSIZE(%rsp)
        movq    %r9, TAB+NUMSIZE+8(%rsp)
        movq    %r10, TAB+NUMSIZE+16(%rsp)
        movq    %r11, TAB+NUMSIZE+24(%rsp)
        movq    %r12, TAB+NUMSIZE+32(%rsp)
        movq    %r13, TAB+NUMSIZE+40(%rsp)
        movq    %r14, TAB+NUMSIZE+48(%rsp)
        movq    %r15, TAB+NUMSIZE+56(%rsp)
        movq    %rax, TAB+NUMSIZE+64(%rsp)

// Compute and record tab[1] = 2 * p, ..., tab[15] = 16 * P

        leaq    TAB+JACSIZE*1(%rsp), %rdi
        leaq    TAB(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    TAB+JACSIZE*2(%rsp), %rdi
        leaq    TAB+JACSIZE*1(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_jadd)

        leaq    TAB+JACSIZE*3(%rsp), %rdi
        leaq    TAB+JACSIZE*1(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    TAB+JACSIZE*4(%rsp), %rdi
        leaq    TAB+JACSIZE*3(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_jadd)

        leaq    TAB+JACSIZE*5(%rsp), %rdi
        leaq    TAB+JACSIZE*2(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    TAB+JACSIZE*6(%rsp), %rdi
        leaq    TAB+JACSIZE*5(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_jadd)

        leaq    TAB+JACSIZE*7(%rsp), %rdi
        leaq    TAB+JACSIZE*3(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    TAB+JACSIZE*8(%rsp), %rdi
        leaq    TAB+JACSIZE*7(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_jadd)

        leaq    TAB+JACSIZE*9(%rsp), %rdi
        leaq    TAB+JACSIZE*4(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    TAB+JACSIZE*10(%rsp), %rdi
        leaq    TAB+JACSIZE*9(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_jadd)

        leaq    TAB+JACSIZE*11(%rsp), %rdi
        leaq    TAB+JACSIZE*5(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    TAB+JACSIZE*12(%rsp), %rdi
        leaq    TAB+JACSIZE*11(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_jadd)

        leaq    TAB+JACSIZE*13(%rsp), %rdi
        leaq    TAB+JACSIZE*6(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    TAB+JACSIZE*14(%rsp), %rdi
        leaq    TAB+JACSIZE*13(%rsp), %rsi
        leaq    TAB(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_jadd)

        leaq    TAB+JACSIZE*15(%rsp), %rdi
        leaq    TAB+JACSIZE*7(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

// Add the recoding constant sum_i(16 * 32^i) to the scalar to allow signed
// digits. The digits of the constant, in lowest-to-highest order, are as
// follows; they are generated dynamically to use fewer large constant loads.
//
// 0x0842108421084210 %rax
// 0x1084210842108421 %rbx
// 0x2108421084210842 %rbx<<1
// 0x4210842108421084 %rbx<<2
// 0x8421084210842108 %rbx<<3
// 0x0842108421084210 %rax
// 0x1084210842108421 %rbx
// 0x2108421084210842 %rbx<<1
// 0x0000000000000084

        movq    $0x1084210842108421, %rax
        movq    %rax, %rbx
        shrq    $1, %rax
        movq    SCALARB(%rsp), %r8
        addq    %rax, %r8
        movq    SCALARB+8(%rsp), %r9
        adcq    %rbx, %r9
        leaq    (%rbx,%rbx), %rcx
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
        movq    SCALARB+48(%rsp), %r14
        adcq    %rbx, %r14
        movq    SCALARB+56(%rsp), %r15
        leaq    (%rbx,%rbx), %rcx
        adcq    %rcx, %r15
        movq    SCALARB+64(%rsp), %rax
        adcq    $0x84, %rax

// Because of the initial reduction the top bitfield (>= bits 520) is <= 1,
// i.e. just a single bit. Record that in %rdi, then shift the whole
// scalar left 56 bits to align the top of the next bitfield with the MSB
// (bits 571..575).

        movq    %rax, %rdi
        shrq    $8, %rdi
        shldq   $56, %r15, %rax
        shldq   $56, %r14, %r15
        shldq   $56, %r13, %r14
        shldq   $56, %r12, %r13
        shldq   $56, %r11, %r12
        shldq   $56, %r10, %r11
        shldq   $56, %r9, %r10
        shldq   $56, %r8, %r9
        shlq    $56, %r8

        movq    %r8, SCALARB(%rsp)
        movq    %r9, SCALARB+8(%rsp)
        movq    %r10, SCALARB+16(%rsp)
        movq    %r11, SCALARB+24(%rsp)
        movq    %r12, SCALARB+32(%rsp)
        movq    %r13, SCALARB+40(%rsp)
        movq    %r14, SCALARB+48(%rsp)
        movq    %r15, SCALARB+56(%rsp)
        movq    %rax, SCALARB+64(%rsp)

// According to the top bit, initialize the accumulator to P or 0. This top
// digit, uniquely, is not recoded so there is no sign adjustment to make.
// We only really need to adjust the z coordinate to zero, but do all three.

        xorl    %ecx, %ecx
        testq   %rdi, %rdi

        movq    TAB(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC(%rsp)
        movq    TAB+8(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+8(%rsp)
        movq    TAB+16(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+16(%rsp)
        movq    TAB+24(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+24(%rsp)
        movq    TAB+32(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+32(%rsp)
        movq    TAB+40(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+40(%rsp)
        movq    TAB+48(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+48(%rsp)
        movq    TAB+56(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+56(%rsp)
        movq    TAB+64(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+64(%rsp)
        movq    TAB+72(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+72(%rsp)
        movq    TAB+80(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+80(%rsp)
        movq    TAB+88(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+88(%rsp)
        movq    TAB+96(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+96(%rsp)
        movq    TAB+104(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+104(%rsp)
        movq    TAB+112(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+112(%rsp)
        movq    TAB+120(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+120(%rsp)
        movq    TAB+128(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+128(%rsp)
        movq    TAB+136(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+136(%rsp)
        movq    TAB+144(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+144(%rsp)
        movq    TAB+152(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+152(%rsp)
        movq    TAB+160(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+160(%rsp)
        movq    TAB+168(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+168(%rsp)
        movq    TAB+176(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+176(%rsp)
        movq    TAB+184(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+184(%rsp)
        movq    TAB+192(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+192(%rsp)
        movq    TAB+200(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+200(%rsp)
        movq    TAB+208(%rsp), %rax
        cmovzq  %rcx, %rax
        movq    %rax, ACC+208(%rsp)

// Convert the table entries to affine form with a single modular inversion
// (Montgomery's simultaneous inversion trick). If P is not the point at
// infinity it has prime order n_521, so all the table entries are finite and
// all their z coordinates are nonzero. If P is the point at infinity the
// affine table is garbage, but that case is detected and fixed at the end.
//
// First compute the prefix products z_0 * ... * z_k for k = 1, ..., 15,
// the last one in "invp", where it is then inverted in place.

        leaq    PRODZ(%rsp), %rdi
        leaq    TAB+2*NUMSIZE(%rsp), %rsi
        leaq    TAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    TAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    TAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    TAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    TAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    TAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    TAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*7(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        leaq    TAB+JACSIZE*8+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*8(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*7(%rsp), %rsi
        leaq    TAB+JACSIZE*9+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*9(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*8(%rsp), %rsi
        leaq    TAB+JACSIZE*10+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*10(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*9(%rsp), %rsi
        leaq    TAB+JACSIZE*11+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*11(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*10(%rsp), %rsi
        leaq    TAB+JACSIZE*12+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*12(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*11(%rsp), %rsi
        leaq    TAB+JACSIZE*13+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    PRODZ+NUMSIZE*13(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*12(%rsp), %rsi
        leaq    TAB+JACSIZE*14+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*13(%rsp), %rsi
        leaq    TAB+JACSIZE*15+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_bignum_inv_p521)

// Now for k = 15, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert tab[k] in place, x := x / z_k^2, y := y / z_k^3.
// Finally convert tab[0] the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*13(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*15+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[15]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*15(%rsp), %rdi
        leaq    TAB+JACSIZE*15(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*15+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*15+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*12(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*14+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[14]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*14(%rsp), %rdi
        leaq    TAB+JACSIZE*14(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*14+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*14+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*11(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*13+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[13]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*13(%rsp), %rdi
        leaq    TAB+JACSIZE*13(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*13+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*13+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*10(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*12+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[12]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*12(%rsp), %rdi
        leaq    TAB+JACSIZE*12(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*12+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*12+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*9(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*11+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[11]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*11(%rsp), %rdi
        leaq    TAB+JACSIZE*11(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*11+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*11+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*8(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*10+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[10]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*10(%rsp), %rdi
        leaq    TAB+JACSIZE*10(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*10+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*10+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*7(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*9+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[9]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*9(%rsp), %rdi
        leaq    TAB+JACSIZE*9(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*9+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*9+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*8+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[8]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*8(%rsp), %rdi
        leaq    TAB+JACSIZE*8(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*8+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*8+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[7]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*7(%rsp), %rdi
        leaq    TAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[6]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*6(%rsp), %rdi
        leaq    TAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[5]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*5(%rsp), %rdi
        leaq    TAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[4]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*4(%rsp), %rdi
        leaq    TAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[3]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*3(%rsp), %rdi
        leaq    TAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[2]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*2(%rsp), %rdi
        leaq    TAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    TAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[1]

        leaq    INVZN(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB+JACSIZE*1(%rsp), %rdi
        leaq    TAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+JACSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    TAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Convert tab[0]

        leaq    INVZN(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)

        leaq    TAB(%rsp), %rdi
        leaq    TAB(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    INVZN(%rsp), %rdi
        leaq    INVZN(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

        leaq    TAB+NUMSIZE(%rsp), %rdi
        leaq    TAB+NUMSIZE(%rsp), %rsi
        leaq    INVZN(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)

// Main loop over size-5 bitfields: double 5 times then add signed digit
// At each stage we shift the scalar left by 5 bits so we can simply pick
// the top 5 bits as the bitfield, saving some fiddle over indexing.

        movl    $520, %ebp

Lp521_jscalarmul_alt_mainloop:
        subq    $5, %rbp

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

        leaq    ACC(%rsp), %rsi
        leaq    ACC(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_jdouble)

// Choose the bitfield and adjust it to sign and magnitude

        movq    SCALARB(%rsp), %r8
        movq    SCALARB+8(%rsp), %r9
        movq    SCALARB+16(%rsp), %r10
        movq    SCALARB+24(%rsp), %r11
        movq    SCALARB+32(%rsp), %r12
        movq    SCALARB+40(%rsp), %r13
        movq    SCALARB+48(%rsp), %r14
        movq    SCALARB+56(%rsp), %r15
        movq    SCALARB+64(%rsp), %rax


        movq    %rax, %rdi
        shrq    $59, %rdi

        shldq   $5, %r15, %rax
        shldq   $5, %r14, %r15
        shldq   $5, %r13, %r14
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
        movq    %r14, SCALARB+48(%rsp)
        movq    %r15, SCALARB+56(%rsp)
        movq    %rax, SCALARB+64(%rsp)

        subq    $16, %rdi
        sbbq    %rsi, %rsi // %rsi = sign of digit (-1 = negative)
        xorq    %rsi, %rdi
        subq    %rsi, %rdi // %rdi = absolute value of digit

// Conditionally select the affine table entry tab[i-1] = i * P in constant
// time, in separate sweeps for x and y. For a zero digit this gives the
// pair x = y = 0, which is not a point on the curve; this is dealt with
// after the addition below.

        xorl    %eax, %eax
        xorl    %ebx, %ebx
        xorl    %ecx, %ecx
        xorl    %edx, %edx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        xorl    %r11d, %r11d
        xorl    %r12d, %r12d
        selectblock(1,0)
        selectblock(2,0)
        selectblock(3,0)
        selectblock(4,0)
        selectblock(5,0)
        selectblock(6,0)
        selectblock(7,0)
        selectblock(8,0)
        selectblock(9,0)
        selectblock(10,0)
        selectblock(11,0)
        selectblock(12,0)
        selectblock(13,0)
        selectblock(14,0)
        selectblock(15,0)
        selectblock(16,0)
        movq    %rax, TABENT(%rsp)
        movq    %rbx, TABENT+8(%rsp)
        movq    %rcx, TABENT+16(%rsp)
        movq    %rdx, TABENT+24(%rsp)
        movq    %r8, TABENT+32(%rsp)
        movq    %r9, TABENT+40(%rsp)
        movq    %r10, TABENT+48(%rsp)
        movq    %r11, TABENT+56(%rsp)
        movq    %r12, TABENT+64(%rsp)

        xorl    %eax, %eax
        xorl    %ebx, %ebx
        xorl    %ecx, %ecx
        xorl    %edx, %edx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        xorl    %r11d, %r11d
        xorl    %r12d, %r12d
        selectblock(1,1)
        selectblock(2,1)
        selectblock(3,1)
        selectblock(4,1)
        selectblock(5,1)
        selectblock(6,1)
        selectblock(7,1)
        selectblock(8,1)
        selectblock(9,1)
        selectblock(10,1)
        selectblock(11,1)
        selectblock(12,1)
        selectblock(13,1)
        selectblock(14,1)
        selectblock(15,1)
        selectblock(16,1)

// Store it to "tabent" with the y coordinate optionally negated.
// This is done carefully to give coordinates < p_521 even in
// the degenerate case y = 0 (when the digit is zero). The
// magnitude of the digit in %rdi is kept for use below.

        movq    %rax, %r13
        orq     %rbx, %r13
        movq    %rcx, %r14
        orq     %rdx, %r14
        movq    %r8, %r15
        orq     %r9, %r15
        orq     %r10, %r13
        orq     %r11, %r14
        orq     %r12, %r15
        orq     %r14, %r13
        orq     %r15, %r13
        cmovzq  %r13, %rsi

        xorq    %rsi, %rax
        xorq    %rsi, %rbx
        xorq    %rsi, %rcx
        xorq    %rsi, %rdx
        xorq    %rsi, %r8
        xorq    %rsi, %r9
        xorq    %rsi, %r10
        xorq    %rsi, %r11
        andq    $0x1FF, %rsi
        xorq    %rsi, %r12

        movq    %rax, TABENT+NUMSIZE(%rsp)
        movq    %rbx, TABENT+NUMSIZE+8(%rsp)
        movq    %rcx, TABENT+NUMSIZE+16(%rsp)
        movq    %rdx, TABENT+NUMSIZE+24(%rsp)
        movq    %r8, TABENT+NUMSIZE+32(%rsp)
        movq    %r9, TABENT+NUMSIZE+40(%rsp)
        movq    %r10, TABENT+NUMSIZE+48(%rsp)
        movq    %r11, TABENT+NUMSIZE+56(%rsp)
        movq    %r12, TABENT+NUMSIZE+64(%rsp)

// Add the entry to the accumulator with a mixed addition, putting the
// result in "tabent", then take that as the new accumulator unless the
// digit was zero, in which case the accumulator is left unchanged. The
// digit is kept in %rbx, which the mixed addition preserves.

        movq    %rdi, %rbx
        leaq    TABENT(%rsp), %rdx
        leaq    ACC(%rsp), %rsi
        leaq    TABENT(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_jmixadd)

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
        movq    ACC+144(%rsp), %rax
        cmovnzq TABENT+144(%rsp), %rax
        movq    %rax, ACC+144(%rsp)
        movq    ACC+152(%rsp), %rax
        cmovnzq TABENT+152(%rsp), %rax
        movq    %rax, ACC+152(%rsp)
        movq    ACC+160(%rsp), %rax
        cmovnzq TABENT+160(%rsp), %rax
        movq    %rax, ACC+160(%rsp)
        movq    ACC+168(%rsp), %rax
        cmovnzq TABENT+168(%rsp), %rax
        movq    %rax, ACC+168(%rsp)
        movq    ACC+176(%rsp), %rax
        cmovnzq TABENT+176(%rsp), %rax
        movq    %rax, ACC+176(%rsp)
        movq    ACC+184(%rsp), %rax
        cmovnzq TABENT+184(%rsp), %rax
        movq    %rax, ACC+184(%rsp)
        movq    ACC+192(%rsp), %rax
        cmovnzq TABENT+192(%rsp), %rax
        movq    %rax, ACC+192(%rsp)
        movq    ACC+200(%rsp), %rax
        cmovnzq TABENT+200(%rsp), %rax
        movq    %rax, ACC+200(%rsp)
        movq    ACC+208(%rsp), %rax
        cmovnzq TABENT+208(%rsp), %rax
        movq    %rax, ACC+208(%rsp)

        testq   %rbp, %rbp
        jne     Lp521_jscalarmul_alt_mainloop

// That's the end of the main loop, and we just need to copy the result
// in "acc" to the output. However, if the input point was the point at
// infinity (z = 0, still intact in tab[0]) the affine table was garbage,
// so in that case return the point at infinity, all coordinates zero.

        movq    TAB+144(%rsp), %rax
        orq     TAB+152(%rsp), %rax
        orq     TAB+160(%rsp), %rax
        orq     TAB+168(%rsp), %rax
        orq     TAB+176(%rsp), %rax
        orq     TAB+184(%rsp), %rax
        orq     TAB+192(%rsp), %rax
        orq     TAB+200(%rsp), %rax
        orq     TAB+208(%rsp), %rax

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
        movq    ACC+144(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 144(%rdi)
        movq    ACC+152(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 152(%rdi)
        movq    ACC+160(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 160(%rdi)
        movq    ACC+168(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 168(%rdi)
        movq    ACC+176(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 176(%rdi)
        movq    ACC+184(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 184(%rdi)
        movq    ACC+192(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 192(%rdi)
        movq    ACC+200(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 200(%rdi)
        movq    ACC+208(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %rcx, 208(%rdi)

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
S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p521_jscalarmul_alt)
#endif

// Local copies of subroutines, complete clones at the moment

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_mod_p521_9)

Lp521_jscalarmul_alt_bignum_mod_p521_9:
        CFI_START
        CFI_PUSH(%rbx)
        movq    0x40(%rsi), %rax
        movl    $0x1ff, %edx
        andq    %rax, %rdx
        shrq    $0x9, %rax
        stc
        adcq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        adcq    $0x0, %rcx
        movq    0x10(%rsi), %r8
        adcq    $0x0, %r8
        movq    0x18(%rsi), %r9
        adcq    $0x0, %r9
        movq    0x20(%rsi), %r10
        adcq    $0x0, %r10
        movq    0x28(%rsi), %r11
        adcq    $0x0, %r11
        movq    0x30(%rsi), %rbx
        adcq    $0x0, %rbx
        movq    0x38(%rsi), %rsi
        adcq    $0x0, %rsi
        adcq    $0x0, %rdx
        cmpq    $0x200, %rdx
        sbbq    $0x0, %rax
        movq    %rax, (%rdi)
        sbbq    $0x0, %rcx
        movq    %rcx, 0x8(%rdi)
        sbbq    $0x0, %r8
        movq    %r8, 0x10(%rdi)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rdi)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rdi)
        sbbq    $0x0, %rbx
        movq    %rbx, 0x30(%rdi)
        sbbq    $0x0, %rsi
        movq    %rsi, 0x38(%rdi)
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0x40(%rdi)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_mod_p521_9)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_mod_n521_9)

Lp521_jscalarmul_alt_bignum_mod_n521_9:
        CFI_START
        movq    0x40(%rsi), %rcx
        movq    $0xfffffffffffffe00, %rax
        orq     %rcx, %rax
        movq    %rax, 0x40(%rdi)
        shrq    $0x9, %rcx
        addq    $0x1, %rcx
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
        imulq   $0x5, %rcx, %rcx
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
        andq    $0x5, %rdx
        subq    %r8, (%rdi)
        sbbq    %r9, 0x8(%rdi)
        sbbq    %r10, 0x10(%rdi)
        sbbq    %r11, 0x18(%rdi)
        sbbq    %rdx, 0x20(%rdi)
        sbbq    %rax, 0x28(%rdi)
        sbbq    %rax, 0x30(%rdi)
        sbbq    %rax, 0x38(%rdi)
        sbbl    %eax, %ecx
        andl    $0x1ff, %ecx
        movq    %rcx, 0x40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_mod_n521_9)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_jadd)

Lp521_jscalarmul_alt_jadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(528)
        movq    %rdi, 0x1f8(%rsp)
        movq    %rsi, 0x200(%rsp)
        movq    %rdx, 0x208(%rsp)
        movq    0x200(%rsp), %rsi
        leaq    0x90(%rsi), %rsi
        leaq    (%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        movq    0x208(%rsp), %rdi
        leaq    0x90(%rdi), %rsi
        leaq    0x168(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rdi
        leaq    0x48(%rsi), %rdx
        leaq    0x90(%rdi), %rsi
        leaq    0x1b0(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rdi
        leaq    0x48(%rdi), %rdx
        leaq    0x90(%rsi), %rsi
        leaq    0x48(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        movq    0x208(%rsp), %rdi
        leaq    (%rdi), %rdx
        leaq    (%rsp), %rsi
        leaq    0x90(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        movq    0x200(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0x168(%rsp), %rsi
        leaq    0x120(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        leaq    0x48(%rsp), %rdx
        leaq    (%rsp), %rsi
        leaq    0x48(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        leaq    0x1b0(%rsp), %rdx
        leaq    0x168(%rsp), %rsi
        leaq    0x1b0(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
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
        movq    0x48(%rsp), %rax
        subq    0x1b0(%rsp), %rax
        movq    0x50(%rsp), %rdx
        sbbq    0x1b8(%rsp), %rdx
        movq    0x58(%rsp), %r8
        sbbq    0x1c0(%rsp), %r8
        movq    0x60(%rsp), %r9
        sbbq    0x1c8(%rsp), %r9
        movq    0x68(%rsp), %r10
        sbbq    0x1d0(%rsp), %r10
        movq    0x70(%rsp), %r11
        sbbq    0x1d8(%rsp), %r11
        movq    0x78(%rsp), %r12
        sbbq    0x1e0(%rsp), %r12
        movq    0x80(%rsp), %r13
        sbbq    0x1e8(%rsp), %r13
        movq    0x88(%rsp), %r14
        sbbq    0x1f0(%rsp), %r14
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
        leaq    0x168(%rsp), %rsi
        leaq    0xd8(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        leaq    0x48(%rsp), %rsi
        leaq    (%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        leaq    0x120(%rsp), %rdx
        leaq    0xd8(%rsp), %rsi
        leaq    0x120(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        leaq    0x90(%rsp), %rdx
        leaq    0xd8(%rsp), %rsi
        leaq    0x90(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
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
        movq    0x200(%rsp), %rsi
        leaq    0x90(%rsi), %rdx
        leaq    0x168(%rsp), %rsi
        leaq    0x168(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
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
        leaq    0x1b0(%rsp), %rdx
        leaq    0xd8(%rsp), %rsi
        leaq    0xd8(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        movq    0x208(%rsp), %rdi
        leaq    0x90(%rdi), %rdx
        leaq    0x168(%rsp), %rsi
        leaq    0x168(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        leaq    0x120(%rsp), %rdx
        leaq    0x48(%rsp), %rsi
        leaq    0x120(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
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
        movq    0x200(%rsp), %rsi
        movq    0x90(%rsi), %r8
        movq    0x98(%rsi), %r9
        movq    0xa0(%rsi), %r10
        movq    0xa8(%rsi), %r11
        movq    0xb0(%rsi), %r12
        movq    0xb8(%rsi), %r13
        movq    0xc0(%rsi), %r14
        movq    0xc8(%rsi), %r15
        movq    0xd0(%rsi), %rbp
        orq     %r9, %r8
        orq     %r11, %r10
        orq     %r13, %r12
        orq     %r15, %r14
        orq     %r10, %r8
        orq     %r14, %r12
        orq     %rbp, %r8
        orq     %r12, %r8
        negq    %r8
        sbbq    %rax, %rax
        movq    0x208(%rsp), %rdi
        movq    0x90(%rdi), %r8
        movq    0x98(%rdi), %r9
        movq    0xa0(%rdi), %r10
        movq    0xa8(%rdi), %r11
        movq    0xb0(%rdi), %r12
        movq    0xb8(%rdi), %r13
        movq    0xc0(%rdi), %r14
        movq    0xc8(%rdi), %r15
        movq    0xd0(%rdi), %rbp
        orq     %r9, %r8
        orq     %r11, %r10
        orq     %r13, %r12
        orq     %r15, %r14
        orq     %r10, %r8
        orq     %r14, %r12
        orq     %rbp, %r8
        orq     %r12, %r8
        negq    %r8
        sbbq    %rdx, %rdx
        cmpq    %rax, %rdx
        movq    0x120(%rsp), %r8
        cmovbq  0x48(%rsi), %r8
        cmova   0x48(%rdi), %r8
        movq    0x128(%rsp), %r9
        cmovbq  0x50(%rsi), %r9
        cmova   0x50(%rdi), %r9
        movq    0x130(%rsp), %r10
        cmovbq  0x58(%rsi), %r10
        cmova   0x58(%rdi), %r10
        movq    0x138(%rsp), %r11
        cmovbq  0x60(%rsi), %r11
        cmova   0x60(%rdi), %r11
        movq    0x140(%rsp), %r12
        cmovbq  0x68(%rsi), %r12
        cmova   0x68(%rdi), %r12
        movq    0x148(%rsp), %r13
        cmovbq  0x70(%rsi), %r13
        cmova   0x70(%rdi), %r13
        movq    0x150(%rsp), %r14
        cmovbq  0x78(%rsi), %r14
        cmova   0x78(%rdi), %r14
        movq    0x158(%rsp), %r15
        cmovbq  0x80(%rsi), %r15
        cmova   0x80(%rdi), %r15
        movq    0x160(%rsp), %rbp
        cmovbq  0x88(%rsi), %rbp
        cmova   0x88(%rdi), %rbp
        movq    %r8, 0x120(%rsp)
        movq    %r9, 0x128(%rsp)
        movq    %r10, 0x130(%rsp)
        movq    %r11, 0x138(%rsp)
        movq    %r12, 0x140(%rsp)
        movq    %r13, 0x148(%rsp)
        movq    %r14, 0x150(%rsp)
        movq    %r15, 0x158(%rsp)
        movq    %rbp, 0x160(%rsp)
        movq    0x168(%rsp), %r8
        cmovbq  0x90(%rsi), %r8
        cmova   0x90(%rdi), %r8
        movq    0x170(%rsp), %r9
        cmovbq  0x98(%rsi), %r9
        cmova   0x98(%rdi), %r9
        movq    0x178(%rsp), %r10
        cmovbq  0xa0(%rsi), %r10
        cmova   0xa0(%rdi), %r10
        movq    0x180(%rsp), %r11
        cmovbq  0xa8(%rsi), %r11
        cmova   0xa8(%rdi), %r11
        movq    0x188(%rsp), %r12
        cmovbq  0xb0(%rsi), %r12
        cmova   0xb0(%rdi), %r12
        movq    0x190(%rsp), %r13
        cmovbq  0xb8(%rsi), %r13
        cmova   0xb8(%rdi), %r13
        movq    0x198(%rsp), %r14
        cmovbq  0xc0(%rsi), %r14
        cmova   0xc0(%rdi), %r14
        movq    0x1a0(%rsp), %r15
        cmovbq  0xc8(%rsi), %r15
        cmova   0xc8(%rdi), %r15
        movq    0x1a8(%rsp), %rbp
        cmovbq  0xd0(%rsi), %rbp
        cmova   0xd0(%rdi), %rbp
        movq    %r8, 0x168(%rsp)
        movq    %r9, 0x170(%rsp)
        movq    %r10, 0x178(%rsp)
        movq    %r11, 0x180(%rsp)
        movq    %r12, 0x188(%rsp)
        movq    %r13, 0x190(%rsp)
        movq    %r14, 0x198(%rsp)
        movq    %r15, 0x1a0(%rsp)
        movq    %rbp, 0x1a8(%rsp)
        movq    (%rsp), %r8
        cmovbq  (%rsi), %r8
        cmova   (%rdi), %r8
        movq    0x8(%rsp), %r9
        cmovbq  0x8(%rsi), %r9
        cmova   0x8(%rdi), %r9
        movq    0x10(%rsp), %r10
        cmovbq  0x10(%rsi), %r10
        cmova   0x10(%rdi), %r10
        movq    0x18(%rsp), %r11
        cmovbq  0x18(%rsi), %r11
        cmova   0x18(%rdi), %r11
        movq    0x20(%rsp), %r12
        cmovbq  0x20(%rsi), %r12
        cmova   0x20(%rdi), %r12
        movq    0x28(%rsp), %r13
        cmovbq  0x28(%rsi), %r13
        cmova   0x28(%rdi), %r13
        movq    0x30(%rsp), %r14
        cmovbq  0x30(%rsi), %r14
        cmova   0x30(%rdi), %r14
        movq    0x38(%rsp), %r15
        cmovbq  0x38(%rsi), %r15
        cmova   0x38(%rdi), %r15
        movq    0x40(%rsp), %rbp
        cmovbq  0x40(%rsi), %rbp
        cmova   0x40(%rdi), %rbp
        movq    0x1f8(%rsp), %rdi
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)
        movq    %r15, 0x38(%rdi)
        movq    %rbp, 0x40(%rdi)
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
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_jdouble)

Lp521_jscalarmul_alt_jdouble:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(520)
        movq    %rdi, 0x1f8(%rsp)
        movq    %rsi, 0x200(%rsp)
        leaq    0x90(%rsi), %rsi
        leaq    (%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        movq    0x200(%rsp), %rsi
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
        leaq    0x48(%rsi), %rsi
        leaq    0x120(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        leaq    0xd8(%rsp), %rdx
        leaq    0x90(%rsp), %rsi
        leaq    0x90(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        movq    0x200(%rsp), %rsi
        movq    (%rsi), %rax
        mulq     0x120(%rsp)
        movq    %rax, 0x1b0(%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    (%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x8(%rsi), %rax
        mulq     0x120(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    %r9, 0x1b8(%rsp)
        xorq    %r12, %r12
        movq    (%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x8(%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x10(%rsi), %rax
        mulq     0x120(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    %r10, 0x1c0(%rsp)
        xorq    %r13, %r13
        movq    (%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x8(%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x10(%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x18(%rsi), %rax
        mulq     0x120(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    %r11, 0x1c8(%rsp)
        xorq    %r14, %r14
        movq    (%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x8(%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x10(%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x18(%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x20(%rsi), %rax
        mulq     0x120(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    %r12, 0x1d0(%rsp)
        xorq    %r15, %r15
        movq    (%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x8(%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x10(%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x18(%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x20(%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x28(%rsi), %rax
        mulq     0x120(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    %r13, 0x1d8(%rsp)
        xorq    %r8, %r8
        movq    (%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        movq    0x8(%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x10(%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x18(%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x20(%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x28(%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x30(%rsi), %rax
        mulq     0x120(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    %r14, 0x1e0(%rsp)
        xorq    %r9, %r9
        movq    (%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    %r9, %r9
        movq    0x8(%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x10(%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x18(%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x20(%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x28(%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x30(%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x38(%rsi), %rax
        mulq     0x120(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    %r15, 0x1e8(%rsp)
        xorq    %r10, %r10
        movq    (%rsi), %rax
        mulq     0x160(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %r10, %r10
        movq    0x8(%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x10(%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x18(%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x28(%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x30(%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x38(%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x40(%rsi), %rax
        mulq     0x120(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    %r8, 0x1f0(%rsp)
        xorq    %r11, %r11
        movq    0x8(%rsi), %rax
        mulq     0x160(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    0x10(%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x18(%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x20(%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x28(%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x30(%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x38(%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x40(%rsi), %rax
        mulq     0x128(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        xorq    %r12, %r12
        movq    0x10(%rsi), %rax
        mulq     0x160(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x18(%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x20(%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x28(%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x30(%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x38(%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x40(%rsi), %rax
        mulq     0x130(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorq    %r13, %r13
        movq    0x18(%rsi), %rax
        mulq     0x160(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x20(%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x28(%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x30(%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x38(%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x40(%rsi), %rax
        mulq     0x138(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        xorq    %r14, %r14
        movq    0x20(%rsi), %rax
        mulq     0x160(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x28(%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x30(%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x38(%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x40(%rsi), %rax
        mulq     0x140(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorq    %r15, %r15
        movq    0x28(%rsi), %rax
        mulq     0x160(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x30(%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x40(%rsi), %rax
        mulq     0x148(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        xorq    %r8, %r8
        movq    0x30(%rsi), %rax
        mulq     0x160(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        movq    0x38(%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rsi), %rax
        mulq     0x150(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x38(%rsi), %rax
        mulq     0x160(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x40(%rsi), %rax
        mulq     0x158(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x40(%rsi), %rax
        imulq   0x160(%rsp), %rax
        addq    %r8, %rax
        movq    0x1f0(%rsp), %r8
        movq    %r8, %rdx
        andq    $0x1ff, %rdx
        shrdq   $0x9, %r9, %r8
        shrdq   $0x9, %r10, %r9
        shrdq   $0x9, %r11, %r10
        shrdq   $0x9, %r12, %r11
        shrdq   $0x9, %r13, %r12
        shrdq   $0x9, %r14, %r13
        shrdq   $0x9, %r15, %r14
        shrdq   $0x9, %rax, %r15
        shrq    $0x9, %rax
        addq    %rax, %rdx
        addq    0x1b0(%rsp), %r8
        adcq    0x1b8(%rsp), %r9
        adcq    0x1c0(%rsp), %r10
        adcq    0x1c8(%rsp), %r11
        adcq    0x1d0(%rsp), %r12
        adcq    0x1d8(%rsp), %r13
        adcq    0x1e0(%rsp), %r14
        adcq    0x1e8(%rsp), %r15
        adcq    $0x0, %rdx
        movq    %r8, 0xd8(%rsp)
        movq    %r9, 0xe0(%rsp)
        movq    %r10, 0xe8(%rsp)
        movq    %r11, 0xf0(%rsp)
        movq    %r12, 0xf8(%rsp)
        movq    %r13, 0x100(%rsp)
        movq    %r14, 0x108(%rsp)
        movq    %r15, 0x110(%rsp)
        movq    %rdx, 0x118(%rsp)
        leaq    0x90(%rsp), %rsi
        leaq    0x168(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        leaq    0x48(%rsp), %rsi
        leaq    0x48(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        movq    $0x9, %rcx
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
        xorq    $0x1ff, %rax
        imulq   %rcx, %rax
        addq    %rax, %rbx
        xorl    %eax, %eax
        movl    $0xc, %ecx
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
        shrq    $0x9, %rdx
        orq     $0xfffffffffffffe00, %rbx
        leaq    0x1(%rdx), %rcx
        addq    %r8, %rcx
        movl    $0x0, %ecx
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
        andq    $0x1ff, %rbx
        movq    %rbx, 0x1a8(%rsp)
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
        leaq    0x120(%rsp), %rsi
        leaq    0x48(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        movq    0x168(%rsp), %rax
        mulq     0x90(%rsp)
        movq    %rax, 0x1b0(%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0x168(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x170(%rsp), %rax
        mulq     0x90(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    %r9, 0x1b8(%rsp)
        xorq    %r12, %r12
        movq    0x168(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x170(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x178(%rsp), %rax
        mulq     0x90(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    %r10, 0x1c0(%rsp)
        xorq    %r13, %r13
        movq    0x168(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x170(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x178(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x180(%rsp), %rax
        mulq     0x90(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    %r11, 0x1c8(%rsp)
        xorq    %r14, %r14
        movq    0x168(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x170(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x178(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x180(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x188(%rsp), %rax
        mulq     0x90(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    %r12, 0x1d0(%rsp)
        xorq    %r15, %r15
        movq    0x168(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x170(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x178(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x180(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x188(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x190(%rsp), %rax
        mulq     0x90(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    %r13, 0x1d8(%rsp)
        xorq    %r8, %r8
        movq    0x168(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        movq    0x170(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x178(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x180(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x188(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x190(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x198(%rsp), %rax
        mulq     0x90(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    %r14, 0x1e0(%rsp)
        xorq    %r9, %r9
        movq    0x168(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    %r9, %r9
        movq    0x170(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x178(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x180(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x188(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x190(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x198(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x1a0(%rsp), %rax
        mulq     0x90(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    %r15, 0x1e8(%rsp)
        xorq    %r10, %r10
        movq    0x168(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %r10, %r10
        movq    0x170(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x178(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x180(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x188(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x190(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x198(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x1a0(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x1a8(%rsp), %rax
        mulq     0x90(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    %r8, 0x1f0(%rsp)
        xorq    %r11, %r11
        movq    0x170(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    0x178(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x180(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x188(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x190(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x198(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x1a0(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x1a8(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        xorq    %r12, %r12
        movq    0x178(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x180(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x188(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x190(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x198(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x1a0(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x1a8(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorq    %r13, %r13
        movq    0x180(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x188(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x190(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x198(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x1a0(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x1a8(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        xorq    %r14, %r14
        movq    0x188(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x190(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x198(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x1a0(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x1a8(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorq    %r15, %r15
        movq    0x190(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x198(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x1a0(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x1a8(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        xorq    %r8, %r8
        movq    0x198(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        movq    0x1a0(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x1a8(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x1a0(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x1a8(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x1a8(%rsp), %rax
        imulq   0xd0(%rsp), %rax
        addq    %r8, %rax
        movq    0x1f0(%rsp), %r8
        movq    %r8, %rdx
        andq    $0x1ff, %rdx
        shrdq   $0x9, %r9, %r8
        shrdq   $0x9, %r10, %r9
        shrdq   $0x9, %r11, %r10
        shrdq   $0x9, %r12, %r11
        shrdq   $0x9, %r13, %r12
        shrdq   $0x9, %r14, %r13
        shrdq   $0x9, %r15, %r14
        shrdq   $0x9, %rax, %r15
        shrq    $0x9, %rax
        addq    %rax, %rdx
        addq    0x1b0(%rsp), %r8
        adcq    0x1b8(%rsp), %r9
        adcq    0x1c0(%rsp), %r10
        adcq    0x1c8(%rsp), %r11
        adcq    0x1d0(%rsp), %r12
        adcq    0x1d8(%rsp), %r13
        adcq    0x1e0(%rsp), %r14
        adcq    0x1e8(%rsp), %r15
        adcq    $0x0, %rdx
        movq    %r8, 0x90(%rsp)
        movq    %r9, 0x98(%rsp)
        movq    %r10, 0xa0(%rsp)
        movq    %r11, 0xa8(%rsp)
        movq    %r12, 0xb0(%rsp)
        movq    %r13, 0xb8(%rsp)
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %rdx, 0xd0(%rsp)
        movq    0x1f8(%rsp), %rdi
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
        movq    0x88(%rsp), %rbx
        xorq    $0x1ff, %rbx
        movq    0x80(%rsp), %r15
        notq    %r15
        shldq   $0x3, %r15, %rbx
        movq    0x78(%rsp), %r14
        notq    %r14
        shldq   $0x3, %r14, %r15
        movq    0x70(%rsp), %r13
        notq    %r13
        shldq   $0x3, %r13, %r14
        movq    0x68(%rsp), %r12
        notq    %r12
        shldq   $0x3, %r12, %r13
        movq    0x60(%rsp), %r11
        notq    %r11
        shldq   $0x3, %r11, %r12
        movq    0x58(%rsp), %r10
        notq    %r10
        shldq   $0x3, %r10, %r11
        movq    0x50(%rsp), %r9
        notq    %r9
        shldq   $0x3, %r9, %r10
        movq    0x48(%rsp), %r8
        notq    %r8
        shldq   $0x3, %r8, %r9
        shlq    $0x3, %r8
        movl    $0x3, %ecx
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
        shrq    $0x9, %rdx
        orq     $0xfffffffffffffe00, %rbx
        leaq    0x1(%rdx), %rcx
        addq    %r8, %rcx
        movl    $0x0, %ecx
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
        andq    $0x1ff, %rbx
        movq    %rbx, 0x88(%rdi)
        movq    0x118(%rsp), %rbx
        movq    0x110(%rsp), %r15
        shldq   $0x2, %r15, %rbx
        movq    0x108(%rsp), %r14
        shldq   $0x2, %r14, %r15
        movq    0x100(%rsp), %r13
        shldq   $0x2, %r13, %r14
        movq    0xf8(%rsp), %r12
        shldq   $0x2, %r12, %r13
        movq    0xf0(%rsp), %r11
        shldq   $0x2, %r11, %r12
        movq    0xe8(%rsp), %r10
        shldq   $0x2, %r10, %r11
        movq    0xe0(%rsp), %r9
        shldq   $0x2, %r9, %r10
        movq    0xd8(%rsp), %r8
        shldq   $0x2, %r8, %r9
        shlq    $0x2, %r8
        movq    0x1a8(%rsp), %rcx
        xorq    $0x1ff, %rcx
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
        shrq    $0x9, %rdx
        orq     $0xfffffffffffffe00, %rbx
        leaq    0x1(%rdx), %rcx
        addq    %r8, %rcx
        movl    $0x0, %ecx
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
        andq    $0x1ff, %rbx
        movq    %rbx, 0x40(%rdi)
        CFI_INC_RSP(520)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_jmixadd)

Lp521_jscalarmul_alt_jmixadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(456)
        movq    %rdi, 0x1b0(%rsp)
        movq    %rsi, 0x1b8(%rsp)
        movq    %rdx, 0x1c0(%rsp)
        movq    0x1b8(%rsp), %rsi
        leaq    0x90(%rsi), %rsi
        leaq    (%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rdi
        leaq    0x48(%rdi), %rdx
        leaq    0x90(%rsi), %rsi
        leaq    0x48(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        movq    0x1c0(%rsp), %rdi
        leaq    (%rdi), %rdx
        leaq    (%rsp), %rsi
        leaq    0x90(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        leaq    0x48(%rsp), %rdx
        leaq    (%rsp), %rsi
        leaq    0x48(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        movq    0x1b8(%rsp), %rsi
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
        leaq    0x168(%rsp), %rsi
        leaq    0xd8(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        leaq    0x48(%rsp), %rsi
        leaq    (%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_sqr_p521)
        movq    0x1b8(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0xd8(%rsp), %rsi
        leaq    0x120(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        leaq    0x90(%rsp), %rdx
        leaq    0xd8(%rsp), %rsi
        leaq    0x90(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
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
        movq    0x1b8(%rsp), %rsi
        leaq    0x90(%rsi), %rdx
        leaq    0x168(%rsp), %rsi
        leaq    0x168(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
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
        movq    0x1b8(%rsp), %rsi
        leaq    0x48(%rsi), %rdx
        leaq    0xd8(%rsp), %rsi
        leaq    0xd8(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
        leaq    0x120(%rsp), %rdx
        leaq    0x48(%rsp), %rsi
        leaq    0x120(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmul_alt_mul_p521)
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
        movq    0x1b8(%rsp), %rsi
        movq    0x90(%rsi), %rax
        movq    0x98(%rsi), %rbx
        movq    0xa0(%rsi), %rdx
        movq    0xa8(%rsi), %rbp
        orq     0xb0(%rsi), %rax
        orq     0xb8(%rsi), %rbx
        orq     0xc0(%rsi), %rdx
        orq     0xc8(%rsi), %rbp
        orq     %rbx, %rax
        orq     %rbp, %rdx
        orq     0xd0(%rsi), %rax
        orq     %rdx, %rax
        movq    0x1c0(%rsp), %rcx
        movq    (%rsp), %rax
        movq    (%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, (%rsp)
        movq    0x8(%rsp), %rax
        movq    0x8(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x8(%rsp)
        movq    0x10(%rsp), %rax
        movq    0x10(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x10(%rsp)
        movq    0x18(%rsp), %rax
        movq    0x18(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x18(%rsp)
        movq    0x20(%rsp), %rax
        movq    0x20(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x20(%rsp)
        movq    0x28(%rsp), %rax
        movq    0x28(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x28(%rsp)
        movq    0x30(%rsp), %rax
        movq    0x30(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x30(%rsp)
        movq    0x38(%rsp), %rax
        movq    0x38(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x38(%rsp)
        movq    0x40(%rsp), %rax
        movq    0x40(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x40(%rsp)
        movq    0x120(%rsp), %rax
        movq    0x48(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x120(%rsp)
        movq    0x128(%rsp), %rax
        movq    0x50(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x128(%rsp)
        movq    0x130(%rsp), %rax
        movq    0x58(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x130(%rsp)
        movq    0x138(%rsp), %rax
        movq    0x60(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x138(%rsp)
        movq    0x140(%rsp), %rax
        movq    0x68(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x140(%rsp)
        movq    0x148(%rsp), %rax
        movq    0x70(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x148(%rsp)
        movq    0x150(%rsp), %rax
        movq    0x78(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x150(%rsp)
        movq    0x158(%rsp), %rax
        movq    0x80(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x158(%rsp)
        movq    0x160(%rsp), %rax
        movq    0x88(%rcx), %rbx
        cmovzq  %rbx, %rax
        movq    %rax, 0x160(%rsp)
        movq    0x1b0(%rsp), %rdi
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
        movl    $0x1, %ebx
        cmovzq  %rbx, %rax
        movq    %rax, 0x90(%rdi)
        movq    0x170(%rsp), %rax
        movl    $0x0, %ebx
        cmovzq  %rbx, %rax
        movq    %rax, 0x98(%rdi)
        movq    0x178(%rsp), %rax
        cmovzq  %rbx, %rax
        movq    %rax, 0xa0(%rdi)
        movq    0x180(%rsp), %rax
        cmovzq  %rbx, %rax
        movq    %rax, 0xa8(%rdi)
        movq    0x188(%rsp), %rax
        cmovzq  %rbx, %rax
        movq    %rax, 0xb0(%rdi)
        movq    0x190(%rsp), %rax
        cmovzq  %rbx, %rax
        movq    %rax, 0xb8(%rdi)
        movq    0x198(%rsp), %rax
        cmovzq  %rbx, %rax
        movq    %rax, 0xc0(%rdi)
        movq    0x1a0(%rsp), %rax
        cmovzq  %rbx, %rax
        movq    %rax, 0xc8(%rdi)
        movq    0x1a8(%rsp), %rax
        cmovzq  %rbx, %rax
        movq    %rax, 0xd0(%rdi)
        CFI_INC_RSP(456)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_inv_p521)

Lp521_jscalarmul_alt_bignum_inv_p521:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(360)
        movq    %rdi, 0x160(%rsp)
        xorl    %eax, %eax
        notq    %rax
        movq    %rax, (%rsp)
        movq    %rax, 0x8(%rsp)
        movq    %rax, 0x10(%rsp)
        movq    %rax, 0x18(%rsp)
        movq    %rax, 0x20(%rsp)
        movq    %rax, 0x28(%rsp)
        movq    %rax, 0x30(%rsp)
        movq    %rax, 0x38(%rsp)
        movl    $0x1ff, %eax
        movq    %rax, 0x40(%rsp)
        movq    0x40(%rsi), %r8
        movl    $0x1ff, %ebx
        andq    %r8, %rbx
        shrq    $0x9, %r8
        stc
        adcq    (%rsi), %r8
        movq    0x8(%rsi), %r9
        adcq    $0x0, %r9
        movq    0x10(%rsi), %r10
        adcq    $0x0, %r10
        movq    0x18(%rsi), %r11
        adcq    $0x0, %r11
        movq    0x20(%rsi), %r12
        adcq    $0x0, %r12
        movq    0x28(%rsi), %r13
        adcq    $0x0, %r13
        movq    0x30(%rsi), %r14
        adcq    $0x0, %r14
        movq    0x38(%rsi), %r15
        adcq    $0x0, %r15
        adcq    $0x0, %rbx
        cmpq    $0x200, %rbx
        sbbq    $0x0, %r8
        movq    %r8, 0x48(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x50(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x58(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x60(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x68(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x70(%rsp)
        sbbq    $0x0, %r14
        movq    %r14, 0x78(%rsp)
        sbbq    $0x0, %r15
        movq    %r15, 0x80(%rsp)
        sbbq    $0x0, %rbx
        andq    $0x1ff, %rbx
        movq    %rbx, 0x88(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x90(%rsp)
        movq    %rax, 0x98(%rsp)
        movq    %rax, 0xa0(%rsp)
        movq    %rax, 0xa8(%rsp)
        movq    %rax, 0xb0(%rsp)
        movq    %rax, 0xb8(%rsp)
        movq    %rax, 0xc0(%rsp)
        movq    %rax, 0xc8(%rsp)
        movq    %rax, 0xd0(%rsp)
        movl    $0x10, %ebx
        movq    %rax, 0xd8(%rsp)
        movq    %rax, 0xe0(%rsp)
        movq    %rax, 0xe8(%rsp)
        movq    %rax, 0xf0(%rsp)
        movq    %rax, 0xf8(%rsp)
        movq    %rbx, 0x100(%rsp)
        movq    %rax, 0x108(%rsp)
        movq    %rax, 0x110(%rsp)
        movq    %rax, 0x118(%rsp)
        movq    $0x15,  0x130(%rsp)
        movq    $0x1,  0x138(%rsp)
        jmp     Lp521_jscalarmul_alt_inv_midloop
Lp521_jscalarmul_alt_inv_loop:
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
        movq    %rdi, 0x120(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi, 0x128(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x48(%rsp), %rax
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
        movq    0x48(%rsp), %rax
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
        movq    0x50(%rsp), %rax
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
        movq    0x50(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x48(%rsp)
        xorl    %esi, %esi
        movq    0x10(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x58(%rsp), %rax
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
        movq    0x58(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x50(%rsp)
        xorl    %ebp, %ebp
        movq    0x18(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x60(%rsp), %rax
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
        movq    0x60(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, 0x58(%rsp)
        xorl    %edi, %edi
        movq    0x20(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x68(%rsp), %rax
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
        movq    0x68(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rcx, %rbx
        movq    %rbx, 0x60(%rsp)
        xorl    %ebx, %ebx
        movq    0x28(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x70(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x20(%rsp)
        xorl    %ebp, %ebp
        movq    0x28(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x70(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $0x3b, %rsi, %rcx
        movq    %rcx, 0x68(%rsp)
        xorl    %ecx, %ecx
        movq    0x30(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x78(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, 0x28(%rsp)
        xorl    %edi, %edi
        movq    0x30(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x78(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x70(%rsp)
        xorl    %esi, %esi
        movq    0x38(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x80(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rcx, %rbx
        movq    %rbx, 0x30(%rsp)
        xorl    %ebx, %ebx
        movq    0x38(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x80(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x78(%rsp)
        movq    0x40(%rsp), %rax
        xorq    %r9, %rax
        movq    %rax, %rbp
        sarq    $0x3f, %rbp
        andq    %r8, %rbp
        negq    %rbp
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x88(%rsp), %rax
        xorq    %r11, %rax
        movq    %rax, %rdx
        sarq    $0x3f, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbp
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $0x3b, %rsi, %rcx
        movq    %rcx, 0x38(%rsp)
        shrdq   $0x3b, %rbp, %rsi
        movq    0x40(%rsp), %rax
        movq    %rsi, 0x40(%rsp)
        xorq    %r13, %rax
        movq    %rax, %rsi
        sarq    $0x3f, %rsi
        andq    %r12, %rsi
        negq    %rsi
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rsi
        movq    0x88(%rsp), %rax
        xorq    %r15, %rax
        movq    %rax, %rdx
        sarq    $0x3f, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rsi
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, 0x80(%rsp)
        shrdq   $0x3b, %rsi, %rbx
        movq    %rbx, 0x88(%rsp)
        movq    0x120(%rsp), %rbx
        movq    0x128(%rsp), %rbp
        xorl    %ecx, %ecx
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xd8(%rsp), %rax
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
        movq    0xd8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xd8(%rsp)
        xorl    %ebx, %ebx
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xe0(%rsp), %rax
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
        movq    0xe0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xe0(%rsp)
        xorl    %ecx, %ecx
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xe8(%rsp), %rax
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
        movq    0xe8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xe8(%rsp)
        xorl    %ebx, %ebx
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xf0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0xa8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0xa8(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xf0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xf0(%rsp)
        xorl    %ecx, %ecx
        movq    0xb0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xf8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0xb0(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0xb0(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xf8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xf8(%rsp)
        xorl    %ebx, %ebx
        movq    0xb8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0x100(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0xb8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0xb8(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x100(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0x100(%rsp)
        xorl    %ecx, %ecx
        movq    0xc0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x108(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0xc0(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0xc0(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0x108(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0x108(%rsp)
        xorl    %ebx, %ebx
        movq    0xc8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0x110(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0xc8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0xc8(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x110(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0x110(%rsp)
        movq    0xd0(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x118(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rcx, %rdx
        movq    %rdx, %rax
        shldq   $0x37, %rbx, %rdx
        sarq    $0x3f, %rax
        addq    %rax, %rdx
        movq    %rdx, %rax
        shlq    $0x9, %rdx
        subq    %rdx, %rbx
        movq    %rax, %rdx
        sarq    $0x3f, %rax
        movq    0x90(%rsp), %rcx
        addq    %rdx, %rcx
        movq    %rcx, 0x90(%rsp)
        movq    0x98(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0x98(%rsp)
        movq    0xa0(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xa0(%rsp)
        movq    0xa8(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xa8(%rsp)
        movq    0xb0(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xb0(%rsp)
        movq    0xb8(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xb8(%rsp)
        movq    0xc0(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xc0(%rsp)
        movq    0xc8(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xc8(%rsp)
        adcq    %rax, %rbx
        movq    0xd0(%rsp), %rax
        movq    %rbx, 0xd0(%rsp)
        xorq    %r13, %rax
        movq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    0x118(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rbx, %rdx
        movq    %rdx, %rax
        shldq   $0x37, %rbp, %rdx
        sarq    $0x3f, %rax
        addq    %rax, %rdx
        movq    %rdx, %rax
        shlq    $0x9, %rdx
        subq    %rdx, %rbp
        movq    %rax, %rdx
        sarq    $0x3f, %rax
        movq    0xd8(%rsp), %rcx
        addq    %rdx, %rcx
        movq    %rcx, 0xd8(%rsp)
        movq    0xe0(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xe0(%rsp)
        movq    0xe8(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xe8(%rsp)
        movq    0xf0(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xf0(%rsp)
        movq    0xf8(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xf8(%rsp)
        movq    0x100(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0x100(%rsp)
        movq    0x108(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0x108(%rsp)
        movq    0x110(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0x110(%rsp)
        adcq    %rax, %rbp
        movq    %rbp, 0x118(%rsp)
Lp521_jscalarmul_alt_inv_midloop:
        movq    0x138(%rsp), %rsi
        movq    (%rsp), %rdx
        movq    0x48(%rsp), %rcx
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
        movq    %rdx, 0x140(%rsp)
        movq    %rbx, 0x148(%rsp)
        movq    %rdi, 0x150(%rsp)
        movq    %rcx, 0x158(%rsp)
        movq    (%rsp), %r12
        imulq   %r12, %rdi
        imulq   %rdx, %r12
        movq    0x48(%rsp), %r13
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
        movq    0x140(%rsp), %rax
        imulq   %r8, %rax
        movq    0x150(%rsp), %rdx
        imulq   %r15, %rdx
        imulq   0x148(%rsp), %r8
        imulq   0x158(%rsp), %r15
        addq    %r8, %r15
        leaq    (%rax,%rdx), %r9
        movq    0x140(%rsp), %rax
        imulq   %r10, %rax
        movq    0x150(%rsp), %rdx
        imulq   %r11, %rdx
        imulq   0x148(%rsp), %r10
        imulq   0x158(%rsp), %r11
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
        movq    %rsi, 0x138(%rsp)
        decq     0x130(%rsp)
        jne     Lp521_jscalarmul_alt_inv_loop
        movq    (%rsp), %rax
        movq    0x48(%rsp), %rcx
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
        movq    %r10, %rbx
        andq    %r11, %rbx
        addq    %rax, %rbx
        xorl    %ecx, %ecx
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        movq    %rbx, 0x90(%rsp)
        adcq    %rdx, %rcx
        xorl    %ebx, %ebx
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        movq    %rcx, 0x98(%rsp)
        adcq    %rdx, %rbx
        xorl    %ecx, %ecx
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        movq    %rbx, 0xa0(%rsp)
        adcq    %rdx, %rcx
        xorl    %ebx, %ebx
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xf0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        movq    %rcx, 0xa8(%rsp)
        adcq    %rdx, %rbx
        xorl    %ecx, %ecx
        movq    0xb0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xf8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        movq    %rbx, 0xb0(%rsp)
        adcq    %rdx, %rcx
        xorl    %ebx, %ebx
        movq    0xb8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0x100(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        movq    %rcx, 0xb8(%rsp)
        adcq    %rdx, %rbx
        xorl    %ecx, %ecx
        movq    0xc0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x108(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        movq    %rbx, 0xc0(%rsp)
        adcq    %rdx, %rcx
        xorl    %ebx, %ebx
        movq    0xc8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0x110(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        movq    %rcx, 0xc8(%rsp)
        adcq    %rdx, %rbx
        movq    0xd0(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x118(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rcx, %rdx
        movq    %rdx, %rax
        shldq   $0x37, %rbx, %rdx
        sarq    $0x3f, %rax
        addq    %rax, %rdx
        movq    %rdx, %rax
        shlq    $0x9, %rdx
        subq    %rdx, %rbx
        movq    %rax, %rdx
        sarq    $0x3f, %rax
        movq    0x90(%rsp), %rcx
        addq    %rdx, %rcx
        movq    %rcx, 0x90(%rsp)
        movq    0x98(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0x98(%rsp)
        movq    0xa0(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xa0(%rsp)
        movq    0xa8(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xa8(%rsp)
        movq    0xb0(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xb0(%rsp)
        movq    0xb8(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xb8(%rsp)
        movq    0xc0(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xc0(%rsp)
        movq    0xc8(%rsp), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0xc8(%rsp)
        adcq    %rax, %rbx
        movq    %rbx, 0xd0(%rsp)
        xorl    %eax, %eax
        notq    %rax
        movq    0x90(%rsp), %r8
        subq    %rax, %r8
        movq    0x98(%rsp), %r9
        sbbq    %rax, %r9
        movq    0xa0(%rsp), %r10
        sbbq    %rax, %r10
        movq    0xa8(%rsp), %r11
        sbbq    %rax, %r11
        movq    0xb0(%rsp), %r12
        sbbq    %rax, %r12
        movq    0xb8(%rsp), %r13
        sbbq    %rax, %r13
        movq    0xc0(%rsp), %r14
        sbbq    %rax, %r14
        movq    0xc8(%rsp), %r15
        sbbq    %rax, %r15
        movl    $0x1ff, %eax
        movq    0xd0(%rsp), %rbp
        sbbq    %rax, %rbp
        cmovbq  0x90(%rsp), %r8
        cmovbq  0x98(%rsp), %r9
        cmovbq  0xa0(%rsp), %r10
        cmovbq  0xa8(%rsp), %r11
        cmovbq  0xb0(%rsp), %r12
        cmovbq  0xb8(%rsp), %r13
        cmovbq  0xc0(%rsp), %r14
        cmovbq  0xc8(%rsp), %r15
        cmovbq  0xd0(%rsp), %rbp
        movq    0x160(%rsp), %rdi
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)
        movq    %r15, 0x38(%rdi)
        movq    %rbp, 0x40(%rdi)
        CFI_INC_RSP(360)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_bignum_inv_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_mul_p521)

Lp521_jscalarmul_alt_mul_p521:
        CFI_START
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
        adcq    $0x0, %r12
        movq    0x10(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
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
        adcq    $0x0, %r13
        movq    0x10(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x18(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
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
        adcq    $0x0, %r14
        movq    0x10(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x18(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x20(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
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
        adcq    $0x0, %r15
        movq    0x10(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x18(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x20(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x28(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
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
        adcq    $0x0, %r8
        movq    0x10(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x18(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x20(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x28(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x30(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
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
        adcq    $0x0, %r9
        movq    0x10(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x18(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x20(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x28(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x30(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x38(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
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
        adcq    $0x0, %r10
        movq    0x10(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x18(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x28(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x30(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x38(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x40(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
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
        adcq    $0x0, %r11
        movq    0x18(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x20(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x28(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x30(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x38(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x40(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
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
        adcq    $0x0, %r12
        movq    0x20(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x28(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x30(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x38(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x40(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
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
        adcq    $0x0, %r13
        movq    0x28(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x30(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x38(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x40(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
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
        adcq    $0x0, %r14
        movq    0x30(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x38(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x40(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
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
        adcq    $0x0, %r15
        movq    0x38(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x40(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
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
        adcq    $0x0, %r8
        movq    0x40(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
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
        andq    $0x1ff, %rdx
        shrdq   $0x9, %r9, %r8
        shrdq   $0x9, %r10, %r9
        shrdq   $0x9, %r11, %r10
        shrdq   $0x9, %r12, %r11
        shrdq   $0x9, %r13, %r12
        shrdq   $0x9, %r14, %r13
        shrdq   $0x9, %r15, %r14
        shrdq   $0x9, %rax, %r15
        shrq    $0x9, %rax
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
        adcq    $0xfffffffffffffe00, %rdx
        cmc
        sbbq    $0x0, %r8
        movq    %r8, (%rdi)
        sbbq    $0x0, %r9
        movq    %r9, 0x8(%rdi)
        sbbq    $0x0, %r10
        movq    %r10, 0x10(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x18(%rdi)
        sbbq    $0x0, %r12
        movq    %r12, 0x20(%rdi)
        sbbq    $0x0, %r13
        movq    %r13, 0x28(%rdi)
        sbbq    $0x0, %r14
        movq    %r14, 0x30(%rdi)
        sbbq    $0x0, %r15
        movq    %r15, 0x38(%rdi)
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0x40(%rdi)
        CFI_INC_RSP(72)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_mul_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_sqr_p521)

Lp521_jscalarmul_alt_sqr_p521:
        CFI_START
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
        adcq    $0x0, %r11
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    %r9, 0x8(%rsp)
        xorq    %r12, %r12
        movq    0x8(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    (%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r12
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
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
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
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
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0x10(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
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
        adcq    $0x0, %r15
        movq    0x10(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0x0, %r15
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
        adcq    $0x0, %r8
        movq    0x10(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r8, %r8
        addq    %rbx, %r14
        adcq    %rcx, %r15
        adcq    $0x0, %r8
        movq    0x18(%rsi), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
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
        adcq    $0x0, %r9
        movq    0x10(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0x18(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r9, %r9
        addq    %rbx, %r15
        adcq    %rcx, %r8
        adcq    $0x0, %r9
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
        adcq    $0x0, %r10
        movq    0x10(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0x18(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r10, %r10
        addq    %rbx, %r8
        adcq    %rcx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rsi), %rax
        mulq    %rax
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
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
        adcq    $0x0, %r11
        movq    0x18(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0x20(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r11, %r11
        addq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    $0x0, %r11
        movq    0x10(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r12, %r12
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x18(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        movq    0x20(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r12, %r12
        addq    %rbx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        movq    0x28(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x18(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x20(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        movq    0x28(%rsi), %rax
        mulq     0x30(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    0x20(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x28(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0x30(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x28(%rsi), %rax
        mulq     0x40(%rsi)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x30(%rsi), %rax
        mulq     0x38(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0x0, %r15
        xorq    %r8, %r8
        movq    0x38(%rsi), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x30(%rsi), %rax
        mulq     0x40(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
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
        andq    $0x1ff, %rdx
        shrdq   $0x9, %r9, %r8
        shrdq   $0x9, %r10, %r9
        shrdq   $0x9, %r11, %r10
        shrdq   $0x9, %r12, %r11
        shrdq   $0x9, %r13, %r12
        shrdq   $0x9, %r14, %r13
        shrdq   $0x9, %r15, %r14
        shrdq   $0x9, %rax, %r15
        shrq    $0x9, %rax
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
        adcq    $0xfffffffffffffe00, %rdx
        cmc
        sbbq    $0x0, %r8
        movq    %r8, (%rdi)
        sbbq    $0x0, %r9
        movq    %r9, 0x8(%rdi)
        sbbq    $0x0, %r10
        movq    %r10, 0x10(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x18(%rdi)
        sbbq    $0x0, %r12
        movq    %r12, 0x20(%rdi)
        sbbq    $0x0, %r13
        movq    %r13, 0x28(%rdi)
        sbbq    $0x0, %r14
        movq    %r14, 0x30(%rdi)
        sbbq    $0x0, %r15
        movq    %r15, 0x38(%rdi)
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0x40(%rdi)
        CFI_INC_RSP(72)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_sqr_p521)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
