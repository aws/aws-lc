// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-384, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[6], point[18], bscalar[6]; output res[18]
//
// extern void p384_montjscalarmuldouble_VARIABLE_TIME
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18],
//    const uint64_t bscalar[static 6]);
//
// Input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain, as for p384_montjscalarmul.
// Thus, if priming indicates Montgomery form, x' = (2^384 * x) mod p_384
// etc., each point argument is a triple (x',y',z') representing the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-384, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 384-bit numbers
// (they are not reduced modulo n_384). If the result is the point at
// infinity, the output is guaranteed to represent it, i.e. to have its z
// coordinate zero.
//
// This function is NOT constant-time: its run time and its memory access
// pattern depend on all the inputs. It is intended for public data only,
// as in ECDSA signature verification.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point, RCX = bscalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point, R9 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"



        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)
        .text
        .balign 32

// Size of individual field elements and points

#define NUMSIZE 48
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in callee-saved registers across the local subroutine calls

#define gtab %rbx
#define j %rbp
#define res %r12
#define digq %r13
#define digg %r14

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition). Inside addchk the
// stack pointer is 8 lower because of the pushed return address, so those
// five also have "_C" versions with the offsets adjusted.

#define ACC 0
#define TMP 144
#define TABENT 288
#define ZZ2 384
#define ZZ3 432

#define ACC_C (8+ACC)
#define TMP_C (8+TMP)
#define TABENT_C (8+TABENT)
#define ZZ2_C (8+ZZ2)
#define ZZ3_C (8+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define JTAB 480
#define ATAB 1632
#define PRODZ 2400
#define INVP 2736
#define INVZ 2784
#define INVZ2 2832
#define INVZ3 2880

// Copies of the scalars, zero-extended to 7 words, and their wNAF digits
// (one signed byte per digit, 385 digits each)

#define SCALARQ 2928
#define SCALARG 2992
#define DIGQ 3056
#define DIGG 3456

#define NSPACE 3856

S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME):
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
        movq    %r9, %rcx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_standard)
Lp384_montjscalarmuldouble_VARIABLE_TIME_standard:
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

// Preserve the "res" input argument and point at the table of G multiples

        movq    %rdi, res
        leaq    S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table)(%rip), gtab

// Copy bscalar to "scalarg", zero-extended to 7 words, and zero the top
// word of "scalarq"

        movq    (%rcx), %rax
        movq    %rax, SCALARG(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, SCALARG+8(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, SCALARG+16(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, SCALARG+24(%rsp)
        movq    32(%rcx), %rax
        movq    %rax, SCALARG+32(%rsp)
        movq    40(%rcx), %rax
        movq    %rax, SCALARG+40(%rsp)
        xorl    %eax, %eax
        movq    %rax, SCALARG+48(%rsp)
        movq    %rax, SCALARQ+48(%rsp)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_384.
// In the following, ZF is set iff the point is at infinity, and then %rax
// is zero.

        movq    96(%rdx), %rax
        orq     104(%rdx), %rax
        orq     112(%rdx), %rax
        orq     120(%rdx), %rax
        orq     128(%rdx), %rax
        orq     136(%rdx), %rax

// Copy the scalar, or 0, to the low 6 words of "scalarq"

        movq    (%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ(%rsp)
        movq    8(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+8(%rsp)
        movq    16(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+16(%rsp)
        movq    24(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+24(%rsp)
        movq    32(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+32(%rsp)
        movq    40(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+40(%rsp)

// Set the first Jacobian table entry to the point, or to G with z = 1 in
// Montgomery form (2^384 mod p_384)

        movq    (%rdx), %r8
        cmovzq  (gtab), %r8
        movq    %r8, JTAB(%rsp)
        movq    8(%rdx), %r8
        cmovzq  8(gtab), %r8
        movq    %r8, JTAB+8(%rsp)
        movq    16(%rdx), %r8
        cmovzq  16(gtab), %r8
        movq    %r8, JTAB+16(%rsp)
        movq    24(%rdx), %r8
        cmovzq  24(gtab), %r8
        movq    %r8, JTAB+24(%rsp)
        movq    32(%rdx), %r8
        cmovzq  32(gtab), %r8
        movq    %r8, JTAB+32(%rsp)
        movq    40(%rdx), %r8
        cmovzq  40(gtab), %r8
        movq    %r8, JTAB+40(%rsp)
        movq    48(%rdx), %r8
        cmovzq  48(gtab), %r8
        movq    %r8, JTAB+48(%rsp)
        movq    56(%rdx), %r8
        cmovzq  56(gtab), %r8
        movq    %r8, JTAB+56(%rsp)
        movq    64(%rdx), %r8
        cmovzq  64(gtab), %r8
        movq    %r8, JTAB+64(%rsp)
        movq    72(%rdx), %r8
        cmovzq  72(gtab), %r8
        movq    %r8, JTAB+72(%rsp)
        movq    80(%rdx), %r8
        cmovzq  80(gtab), %r8
        movq    %r8, JTAB+80(%rsp)
        movq    88(%rdx), %r8
        cmovzq  88(gtab), %r8
        movq    %r8, JTAB+88(%rsp)
        movq    96(%rdx), %r8
        movq    $0xffffffff00000001, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+96(%rsp)
        movq    104(%rdx), %r8
        movq    $0x00000000ffffffff, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+104(%rsp)
        movq    112(%rdx), %r8
        movq    $0x0000000000000001, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+112(%rsp)
        movq    120(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+120(%rsp)
        movq    128(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+128(%rsp)
        movq    136(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+136(%rsp)

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        leaq    DIGQ(%rsp), %rdi
        leaq    SCALARQ(%rsp), %rsi
        movl    $5, %edx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_recode)

        leaq    DIGG(%rsp), %rdi
        leaq    SCALARG(%rsp), %rsi
        movl    $7, %edx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_384, none of these additions is exceptional.

        leaq    TMP(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)

        leaq    JTAB+JACSIZE*1(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        leaq    JTAB+JACSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        leaq    JTAB+JACSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        leaq    JTAB+JACSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        leaq    JTAB+JACSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        leaq    JTAB+JACSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

        leaq    JTAB+JACSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        leaq    PRODZ(%rsp), %rdi
        leaq    JTAB+2*NUMSIZE(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_p384)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 7

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 6

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 5

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 4

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 3

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 2

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 1

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*1(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+AFFSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Convert entry 0

        leaq    INVZ2(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ATAB+NUMSIZE(%rsp), %rdi
        leaq    JTAB+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

// Initialize the accumulator to the point at infinity (all zeros)

        xorl    %eax, %eax
        movq    %rax, ACC(%rsp)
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

// Main loop over the digit positions from the top, j = 384, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        leaq    DIGQ(%rsp), digq
        leaq    DIGG(%rsp), digg
        movl    $384, %ebp

Lp384_montjscalarmuldouble_VARIABLE_TIME_mainloop:
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)

        movzbl (digq,j), %esi
        testl   %esi, %esi
        jz      Lp384_montjscalarmuldouble_VARIABLE_TIME_skipq
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        leaq    ATAB(%rsp), %rdi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk)
Lp384_montjscalarmuldouble_VARIABLE_TIME_skipq:

        movzbl (digg,j), %esi
        testl   %esi, %esi
        jz      Lp384_montjscalarmuldouble_VARIABLE_TIME_skipg
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    gtab, %rdi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk)
Lp384_montjscalarmuldouble_VARIABLE_TIME_skipg:

        subq    $1, j
        jnc     Lp384_montjscalarmuldouble_VARIABLE_TIME_mainloop

// Copy the result to the output

        movq    ACC(%rsp), %rax
        movq    %rax, (res)
        movq    ACC+8(%rsp), %rax
        movq    %rax, 8(res)
        movq    ACC+16(%rsp), %rax
        movq    %rax, 16(res)
        movq    ACC+24(%rsp), %rax
        movq    %rax, 24(res)
        movq    ACC+32(%rsp), %rax
        movq    %rax, 32(res)
        movq    ACC+40(%rsp), %rax
        movq    %rax, 40(res)
        movq    ACC+48(%rsp), %rax
        movq    %rax, 48(res)
        movq    ACC+56(%rsp), %rax
        movq    %rax, 56(res)
        movq    ACC+64(%rsp), %rax
        movq    %rax, 64(res)
        movq    ACC+72(%rsp), %rax
        movq    %rax, 72(res)
        movq    ACC+80(%rsp), %rax
        movq    %rax, 80(res)
        movq    ACC+88(%rsp), %rax
        movq    %rax, 88(res)
        movq    ACC+96(%rsp), %rax
        movq    %rax, 96(res)
        movq    ACC+104(%rsp), %rax
        movq    %rax, 104(res)
        movq    ACC+112(%rsp), %rax
        movq    %rax, 112(res)
        movq    ACC+120(%rsp), %rax
        movq    %rax, 120(res)
        movq    ACC+128(%rsp), %rax
        movq    %rax, 128(res)
        movq    ACC+136(%rsp), %rax
        movq    %rax, 136(res)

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
S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME)
#endif

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^384. RDI points at the
// output, 385 signed bytes d_0, ..., d_384; RSI at k as 7 words, the top one
// zero; RDX is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// Registers: %r8 = w, %r9 = 0, %r10 = 2^(w-1), %r11 = i, %rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_recode)

Lp384_montjscalarmuldouble_VARIABLE_TIME_recode:
        CFI_START
        movq    %rdx, %r8
        movl    %edx, %ecx
        movl    $1, %r9d
        shlq    %cl, %r9
        decl    %ecx
        movl    $1, %r10d
        shlq    %cl, %r10
        decq    %r9
        movq    (%rsi), %rax
        andq    %r9, %rax
        xorl    %r9d, %r9d
        xorl    %r11d, %r11d
Lp384_montjscalarmuldouble_VARIABLE_TIME_recode_loop:
        movq    %rax, %rcx
        andq    %r10, %rcx
        leaq    (%rcx,%rcx), %rdx
        negq    %rdx
        addq    %rax, %rdx
        shrq    $1, %rax
        cmovcq  %rcx, %rax
        cmovncq %r9, %rdx
        movb     %dl, (%rdi,%r11)
        leaq    (%r11,%r8), %rcx
        movq    %rcx, %rdx
        shrq    $6, %rdx
        movq    (%rsi,%rdx,8), %rdx
        shrq    %cl, %rdx
        andl    $1, %edx
        negq    %rdx
        andq    %r10, %rdx
        addq    %rdx, %rax
        incq    %r11
        cmpq    $385, %r11
        jnz     Lp384_montjscalarmuldouble_VARIABLE_TIME_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// RDI points at an affine table whose entry i (at RDI + 96 * i) is (2 * i + 1)
// times some point, RSI is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// Only %rax, %rcx, %rdx, %rsi, %rdi and %r8-r10 are modified here; the local
// subroutines called preserve %rbx, %rbp and %r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk)

Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk:
        CFI_START

// Point at the table entry, RDI + 96 * (|d| >> 1)

        movq    %rsi, %rax
        negq    %rax
        cmovs   %rsi, %rax
        shrq    $1, %rax
        leaq    (%rax,%rax,2), %rax
        shlq    $5, %rax
        addq    %rax, %rdi

// Copy it to "tabent", with y replaced by p_384 - y if d < 0

        movq    (%rdi), %rax
        movq    %rax, TABENT_C(%rsp)
        movq    8(%rdi), %rax
        movq    %rax, TABENT_C+8(%rsp)
        movq    16(%rdi), %rax
        movq    %rax, TABENT_C+16(%rsp)
        movq    24(%rdi), %rax
        movq    %rax, TABENT_C+24(%rsp)
        movq    32(%rdi), %rax
        movq    %rax, TABENT_C+32(%rsp)
        movq    40(%rdi), %rax
        movq    %rax, TABENT_C+40(%rsp)
        movq    $0x00000000ffffffff, %rax
        subq    48(%rdi), %rax
        movq    $0xffffffff00000000, %rcx
        sbbq    56(%rdi), %rcx
        movq    $0xfffffffffffffffe, %rdx
        sbbq    64(%rdi), %rdx
        movq    $0xffffffffffffffff, %r8
        sbbq    72(%rdi), %r8
        movq    $0xffffffffffffffff, %r9
        sbbq    80(%rdi), %r9
        movq    $0xffffffffffffffff, %r10
        sbbq    88(%rdi), %r10
        testq   %rsi, %rsi
        cmovns  48(%rdi), %rax
        cmovns  56(%rdi), %rcx
        cmovns  64(%rdi), %rdx
        cmovns  72(%rdi), %r8
        cmovns  80(%rdi), %r9
        cmovns  88(%rdi), %r10
        movq    %rax, TABENT_C+48(%rsp)
        movq    %rcx, TABENT_C+56(%rsp)
        movq    %rdx, TABENT_C+64(%rsp)
        movq    %r8, TABENT_C+72(%rsp)
        movq    %r9, TABENT_C+80(%rsp)
        movq    %r10, TABENT_C+88(%rsp)

// Mixed addition tmp := acc + tabent

        leaq    TMP_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        leaq    TABENT_C(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        movq    TMP_C+96(%rsp), %rax
        orq     TMP_C+104(%rsp), %rax
        orq     TMP_C+112(%rsp), %rax
        orq     TMP_C+120(%rsp), %rax
        orq     TMP_C+128(%rsp), %rax
        orq     TMP_C+136(%rsp), %rax
        jnz     Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        leaq    ZZ2_C(%rsp), %rdi
        leaq    ACC_C+96(%rsp), %rsi
        leaq    ACC_C+96(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ZZ3_C(%rsp), %rdi
        leaq    ZZ2_C(%rsp), %rsi
        leaq    ACC_C+96(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        leaq    ZZ2_C(%rsp), %rdi
        leaq    TABENT_C+48(%rsp), %rsi
        leaq    ZZ3_C(%rsp), %rdx
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

        movq    ZZ2_C(%rsp), %rax
        xorq    ACC_C+48(%rsp), %rax
        movq    ZZ2_C+8(%rsp), %rcx
        xorq    ACC_C+56(%rsp), %rcx
        movq    ZZ2_C+16(%rsp), %rdx
        xorq    ACC_C+64(%rsp), %rdx
        movq    ZZ2_C+24(%rsp), %r8
        xorq    ACC_C+72(%rsp), %r8
        movq    ZZ2_C+32(%rsp), %r9
        xorq    ACC_C+80(%rsp), %r9
        movq    ZZ2_C+40(%rsp), %r10
        xorq    ACC_C+88(%rsp), %r10
        orq     %rcx, %rax
        orq     %r8, %rdx
        orq     %r10, %r9
        orq     %rdx, %rax
        orq     %r9, %rax
        jnz     Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_copy

        leaq    ACC_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)
        jmp     Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_end

Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_copy:
        movq    TMP_C(%rsp), %rax
        movq    %rax, ACC_C(%rsp)
        movq    TMP_C+8(%rsp), %rax
        movq    %rax, ACC_C+8(%rsp)
        movq    TMP_C+16(%rsp), %rax
        movq    %rax, ACC_C+16(%rsp)
        movq    TMP_C+24(%rsp), %rax
        movq    %rax, ACC_C+24(%rsp)
        movq    TMP_C+32(%rsp), %rax
        movq    %rax, ACC_C+32(%rsp)
        movq    TMP_C+40(%rsp), %rax
        movq    %rax, ACC_C+40(%rsp)
        movq    TMP_C+48(%rsp), %rax
        movq    %rax, ACC_C+48(%rsp)
        movq    TMP_C+56(%rsp), %rax
        movq    %rax, ACC_C+56(%rsp)
        movq    TMP_C+64(%rsp), %rax
        movq    %rax, ACC_C+64(%rsp)
        movq    TMP_C+72(%rsp), %rax
        movq    %rax, ACC_C+72(%rsp)
        movq    TMP_C+80(%rsp), %rax
        movq    %rax, ACC_C+80(%rsp)
        movq    TMP_C+88(%rsp), %rax
        movq    %rax, ACC_C+88(%rsp)
        movq    TMP_C+96(%rsp), %rax
        movq    %rax, ACC_C+96(%rsp)
        movq    TMP_C+104(%rsp), %rax
        movq    %rax, ACC_C+104(%rsp)
        movq    TMP_C+112(%rsp), %rax
        movq    %rax, ACC_C+112(%rsp)
        movq    TMP_C+120(%rsp), %rax
        movq    %rax, ACC_C+120(%rsp)
        movq    TMP_C+128(%rsp), %rax
        movq    %rax, ACC_C+128(%rsp)
        movq    TMP_C+136(%rsp), %rax
        movq    %rax, ACC_C+136(%rsp)

Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_addchk)

// Local copies of subroutines. The point operations p384_montjadd and
// p384_montjmixadd are the library code with each field multiplication and
// squaring (also the almost-Montgomery squarings) done by a call of the local
// copy of bignum_montmul_p384 or bignum_montsqr_p384, followed by a reload of
// the pointers that the call overwrites; p384_montjdouble and the other
// subroutines are complete clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(360)
        movq    %rsi, 0x150(%rsp)
        movq    %rdx, 0x158(%rsp)
        movq    %rdi, 0x160(%rsp)
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x158(%rsp), %rsi
        leaq    0xf0(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rsi), %rdx
        leaq    0x120(%rsp), %rdi
        leaq    0x60(%rcx), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rcx), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x158(%rsp), %rcx
        leaq    (%rcx), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rsp), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x120(%rsp), %rdx
        leaq    0x120(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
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
        leaq    0x90(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    (%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x60(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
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
        leaq    0x60(%rsi), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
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
        leaq    0x120(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x158(%rsp), %rcx
        leaq    0x60(%rcx), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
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
        movq    0x160(%rsp), %rdi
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
        cmovzq  %r12, %r8
        cmovzq  %r13, %r9
        cmovzq  %r14, %r10
        cmovzq  %r15, %r11
        cmovzq  %rdx, %rbx
        cmovzq  %rcx, %rbp
        orq     %r13, %r12
        orq     %r15, %r14
        orq     %rcx, %rdx
        orq     %r14, %r12
        orq     %r12, %rdx
        negq    %rdx
        sbbq    %rdx, %rdx
        cmpq    %rdx, %rax
        cmovzq  0xf0(%rsp), %r8
        cmovzq  0xf8(%rsp), %r9
        cmovzq  0x100(%rsp), %r10
        cmovzq  0x108(%rsp), %r11
        cmovzq  0x110(%rsp), %rbx
        cmovzq  0x118(%rsp), %rbp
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
        cmovnbe (%rcx), %r8
        movq    0x8(%rsp), %r9
        cmovbq  0x8(%rsi), %r9
        cmovnbe 0x8(%rcx), %r9
        movq    0x10(%rsp), %r10
        cmovbq  0x10(%rsi), %r10
        cmovnbe 0x10(%rcx), %r10
        movq    0x18(%rsp), %r11
        cmovbq  0x18(%rsi), %r11
        cmovnbe 0x18(%rcx), %r11
        movq    0x20(%rsp), %rbx
        cmovbq  0x20(%rsi), %rbx
        cmovnbe 0x20(%rcx), %rbx
        movq    0x28(%rsp), %rbp
        cmovbq  0x28(%rsi), %rbp
        cmovnbe 0x28(%rcx), %rbp
        movq    0xc0(%rsp), %r12
        cmovbq  0x30(%rsi), %r12
        cmovnbe 0x30(%rcx), %r12
        movq    0xc8(%rsp), %r13
        cmovbq  0x38(%rsi), %r13
        cmovnbe 0x38(%rcx), %r13
        movq    0xd0(%rsp), %r14
        cmovbq  0x40(%rsi), %r14
        cmovnbe 0x40(%rcx), %r14
        movq    0xd8(%rsp), %r15
        cmovbq  0x48(%rsi), %r15
        cmovnbe 0x48(%rcx), %r15
        movq    0xe0(%rsp), %rdx
        cmovbq  0x50(%rsi), %rdx
        cmovnbe 0x50(%rcx), %rdx
        movq    0xe8(%rsp), %rax
        cmovbq  0x58(%rsi), %rax
        cmovnbe 0x58(%rcx), %rax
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
        CFI_INC_RSP(360)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)

Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(344)
        movq    %rdi, 0x150(%rsp)
        movq    0x60(%rsi), %rdx
        mulxq   0x68(%rsi), %r9, %r10
        mulxq   0x78(%rsi), %r11, %r12
        mulxq   0x88(%rsi), %r13, %r14
        movq    0x78(%rsi), %rdx
        mulxq   0x80(%rsi), %r15, %rcx
        xorl    %ebp, %ebp
        movq    0x70(%rsi), %rdx
        mulxq   0x60(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x68(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x68(%rsi), %rdx
        mulxq   0x78(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x80(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x88(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rcx
        adcq    %rbp, %rcx
        xorl    %ebp, %ebp
        movq    0x80(%rsi), %rdx
        mulxq   0x60(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    0x70(%rsi), %rdx
        mulxq   0x78(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x80(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x88(%rsi), %rax, %rdx
        adcxq   %rax, %r15
        adoxq   %rdx, %rcx
        movq    0x88(%rsi), %rdx
        mulxq   0x80(%rsi), %rbx, %rbp
        mulxq   0x78(%rsi), %rax, %rdx
        adcxq   %rax, %rcx
        adoxq   %rdx, %rbx
        movl    $0x0, %eax
        adcxq   %rax, %rbx
        adoxq   %rax, %rbp
        adcq    %rax, %rbp
        xorq    %rax, %rax
        movq    0x60(%rsi), %rdx
        mulxq   0x60(%rsi), %r8, %rax
        adcxq   %r9, %r9
        adoxq   %rax, %r9
        movq    0x68(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x70(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x78(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %r15, %r15
        adoxq   %rdx, %r15
        movq    0x80(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    0x88(%rsi), %rdx
        mulxq   %rdx, %rax, %rdi
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        movl    $0x0, %eax
        adcxq   %rax, %rdi
        adoxq   %rax, %rdi
        movq    %rbx, (%rsp)
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r8, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r8
        addq    %rbx, %rax
        adcq    %rdx, %r8
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r9
        sbbq    %r8, %r10
        sbbq    %rbx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rdx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r9, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r9
        addq    %rbx, %rax
        adcq    %rdx, %r9
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r10
        sbbq    %r9, %r11
        sbbq    %rbx, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rdx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r10, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r10
        addq    %rbx, %rax
        adcq    %rdx, %r10
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r11
        sbbq    %r10, %r12
        sbbq    %rbx, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rdx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r11, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r11
        addq    %rbx, %rax
        adcq    %rdx, %r11
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r12
        sbbq    %r11, %r13
        sbbq    %rbx, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rdx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r12, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r12
        addq    %rbx, %rax
        adcq    %rdx, %r12
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r13
        sbbq    %r12, %r8
        sbbq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rdx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r13, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r13
        addq    %rbx, %rax
        adcq    %rdx, %r13
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r8
        sbbq    %r13, %r9
        sbbq    %rbx, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rdx, %r13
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
        movq    0x30(%rsi), %rdx
        mulxq   0x38(%rsi), %r9, %r10
        mulxq   0x48(%rsi), %r11, %r12
        mulxq   0x58(%rsi), %r13, %r14
        movq    0x48(%rsi), %rdx
        mulxq   0x50(%rsi), %r15, %rcx
        xorl    %ebp, %ebp
        movq    0x40(%rsi), %rdx
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x38(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x38(%rsi), %rdx
        mulxq   0x48(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x50(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x58(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rcx
        adcq    %rbp, %rcx
        xorl    %ebp, %ebp
        movq    0x50(%rsi), %rdx
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    0x40(%rsi), %rdx
        mulxq   0x48(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x50(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x58(%rsi), %rax, %rdx
        adcxq   %rax, %r15
        adoxq   %rdx, %rcx
        movq    0x58(%rsi), %rdx
        mulxq   0x50(%rsi), %rbx, %rbp
        mulxq   0x48(%rsi), %rax, %rdx
        adcxq   %rax, %rcx
        adoxq   %rdx, %rbx
        movl    $0x0, %eax
        adcxq   %rax, %rbx
        adoxq   %rax, %rbp
        adcq    %rax, %rbp
        xorq    %rax, %rax
        movq    0x30(%rsi), %rdx
        mulxq   0x30(%rsi), %r8, %rax
        adcxq   %r9, %r9
        adoxq   %rax, %r9
        movq    0x38(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x40(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x48(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %r15, %r15
        adoxq   %rdx, %r15
        movq    0x50(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    0x58(%rsi), %rdx
        mulxq   %rdx, %rax, %rdi
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        movl    $0x0, %eax
        adcxq   %rax, %rdi
        adoxq   %rax, %rdi
        movq    %rbx, 0x30(%rsp)
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r8, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r8
        addq    %rbx, %rax
        adcq    %rdx, %r8
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r9
        sbbq    %r8, %r10
        sbbq    %rbx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rdx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r9, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r9
        addq    %rbx, %rax
        adcq    %rdx, %r9
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r10
        sbbq    %r9, %r11
        sbbq    %rbx, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rdx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r10, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r10
        addq    %rbx, %rax
        adcq    %rdx, %r10
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r11
        sbbq    %r10, %r12
        sbbq    %rbx, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rdx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r11, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r11
        addq    %rbx, %rax
        adcq    %rdx, %r11
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r12
        sbbq    %r11, %r13
        sbbq    %rbx, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rdx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r12, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r12
        addq    %rbx, %rax
        adcq    %rdx, %r12
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r13
        sbbq    %r12, %r8
        sbbq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rdx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r13, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r13
        addq    %rbx, %rax
        adcq    %rdx, %r13
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r8
        sbbq    %r13, %r9
        sbbq    %rbx, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rdx, %r13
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
        movq    0xc0(%rsp), %rdx
        xorl    %r15d, %r15d
        mulxq   0xf0(%rsp), %r8, %r9
        mulxq   0xf8(%rsp), %rbx, %r10
        addq    %rbx, %r9
        mulxq   0x100(%rsp), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0x108(%rsp), %rbx, %r12
        adcq    %rbx, %r11
        mulxq   0x110(%rsp), %rbx, %r13
        adcq    %rbx, %r12
        mulxq   0x118(%rsp), %rbx, %r14
        adcq    %rbx, %r13
        adcq    %r15, %r14
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r8, %rbx
        adcq    %r8, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rbx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rdx
        addq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0xc8(%rsp), %rdx
        xorl    %r8d, %r8d
        mulxq   0xf0(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0xf8(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x100(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x108(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x110(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r8, %r15
        mulxq   0x118(%rsp), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r8, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r9, %rbx
        adcq    %r9, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rbx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rdx
        addq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xd0(%rsp), %rdx
        xorl    %r9d, %r9d
        mulxq   0xf0(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0xf8(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x100(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x108(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x110(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adoxq   %r9, %r8
        mulxq   0x118(%rsp), %rax, %rbx
        adcq    %rax, %r15
        adcq    %rbx, %r8
        adcq    %r9, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r10, %rbx
        adcq    %r10, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rbx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rdx
        addq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0xd8(%rsp), %rdx
        xorl    %r10d, %r10d
        mulxq   0xf0(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0xf8(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x100(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x108(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x110(%rsp), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        adoxq   %r10, %r9
        mulxq   0x118(%rsp), %rax, %rbx
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %r10, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r11, %rbx
        adcq    %r11, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rbx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rdx
        addq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0xe0(%rsp), %rdx
        xorl    %r11d, %r11d
        mulxq   0xf0(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0xf8(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x100(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x108(%rsp), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x110(%rsp), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        adoxq   %r11, %r10
        mulxq   0x118(%rsp), %rax, %rbx
        adcq    %rax, %r9
        adcq    %rbx, %r10
        adcq    %r11, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r12, %rbx
        adcq    %r12, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rbx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rdx
        addq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0xe8(%rsp), %rdx
        xorl    %r12d, %r12d
        mulxq   0xf0(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0xf8(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x100(%rsp), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x108(%rsp), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x110(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        adoxq   %r12, %r11
        mulxq   0x118(%rsp), %rax, %rbx
        adcq    %rax, %r10
        adcq    %rbx, %r11
        adcq    %r12, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r13, %rbx
        adcq    %r13, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rbx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rdx
        addq    %rdx, %r11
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
        movq    0x60(%rsp), %rdx
        mulxq   0x68(%rsp), %r9, %r10
        mulxq   0x78(%rsp), %r11, %r12
        mulxq   0x88(%rsp), %r13, %r14
        movq    0x78(%rsp), %rdx
        mulxq   0x80(%rsp), %r15, %rcx
        xorl    %ebp, %ebp
        movq    0x70(%rsp), %rdx
        mulxq   0x60(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x68(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x68(%rsp), %rdx
        mulxq   0x78(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x80(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x88(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rcx
        adcq    %rbp, %rcx
        xorl    %ebp, %ebp
        movq    0x80(%rsp), %rdx
        mulxq   0x60(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    0x70(%rsp), %rdx
        mulxq   0x78(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x80(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x88(%rsp), %rax, %rdx
        adcxq   %rax, %r15
        adoxq   %rdx, %rcx
        movq    0x88(%rsp), %rdx
        mulxq   0x80(%rsp), %rbx, %rbp
        mulxq   0x78(%rsp), %rax, %rdx
        adcxq   %rax, %rcx
        adoxq   %rdx, %rbx
        movl    $0x0, %eax
        adcxq   %rax, %rbx
        adoxq   %rax, %rbp
        adcq    %rax, %rbp
        xorq    %rax, %rax
        movq    0x60(%rsp), %rdx
        mulxq   0x60(%rsp), %r8, %rax
        adcxq   %r9, %r9
        adoxq   %rax, %r9
        movq    0x68(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x70(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x78(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %r15, %r15
        adoxq   %rdx, %r15
        movq    0x80(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    0x88(%rsp), %rdx
        mulxq   %rdx, %rax, %rdi
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        movl    $0x0, %eax
        adcxq   %rax, %rdi
        adoxq   %rax, %rdi
        movq    %rbx, 0x120(%rsp)
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r8, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r8
        addq    %rbx, %rax
        adcq    %rdx, %r8
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r9
        sbbq    %r8, %r10
        sbbq    %rbx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rdx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r9, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r9
        addq    %rbx, %rax
        adcq    %rdx, %r9
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r10
        sbbq    %r9, %r11
        sbbq    %rbx, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rdx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r10, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r10
        addq    %rbx, %rax
        adcq    %rdx, %r10
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r11
        sbbq    %r10, %r12
        sbbq    %rbx, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rdx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r11, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r11
        addq    %rbx, %rax
        adcq    %rdx, %r11
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r12
        sbbq    %r11, %r13
        sbbq    %rbx, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rdx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r12, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r12
        addq    %rbx, %rax
        adcq    %rdx, %r12
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r13
        sbbq    %r12, %r8
        sbbq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rdx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r13, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r13
        addq    %rbx, %rax
        adcq    %rdx, %r13
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r8
        sbbq    %r13, %r9
        sbbq    %rbx, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rdx, %r13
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
        movq    0x30(%rsp), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %r8, %r9
        mulxq   0x8(%rsi), %rbx, %r10
        addq    %rbx, %r9
        mulxq   0x10(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0x18(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        mulxq   0x20(%rsi), %rbx, %r13
        adcq    %rbx, %r12
        mulxq   0x28(%rsi), %rbx, %r14
        adcq    %rbx, %r13
        adcq    %r15, %r14
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r8, %rbx
        adcq    %r8, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rbx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rdx
        addq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x38(%rsp), %rdx
        xorl    %r8d, %r8d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r8, %r15
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r8, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r9, %rbx
        adcq    %r9, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rbx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rdx
        addq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x40(%rsp), %rdx
        xorl    %r9d, %r9d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adoxq   %r9, %r8
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r15
        adcq    %rbx, %r8
        adcq    %r9, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r10, %rbx
        adcq    %r10, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rbx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rdx
        addq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x48(%rsp), %rdx
        xorl    %r10d, %r10d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        adoxq   %r10, %r9
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %r10, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r11, %rbx
        adcq    %r11, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rbx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rdx
        addq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x50(%rsp), %rdx
        xorl    %r11d, %r11d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        adoxq   %r11, %r10
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r9
        adcq    %rbx, %r10
        adcq    %r11, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r12, %rbx
        adcq    %r12, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rbx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rdx
        addq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rsp), %rdx
        xorl    %r12d, %r12d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        adoxq   %r12, %r11
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r10
        adcq    %rbx, %r11
        adcq    %r12, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r13, %rbx
        adcq    %r13, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rbx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rdx
        addq    %rdx, %r11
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
        movq    0xf0(%rsp), %rdx
        mulxq   0xf8(%rsp), %r9, %r10
        mulxq   0x108(%rsp), %r11, %r12
        mulxq   0x118(%rsp), %r13, %r14
        movq    0x108(%rsp), %rdx
        mulxq   0x110(%rsp), %r15, %rcx
        xorl    %ebp, %ebp
        movq    0x100(%rsp), %rdx
        mulxq   0xf0(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0xf8(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0xf8(%rsp), %rdx
        mulxq   0x108(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x110(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x118(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rcx
        adcq    %rbp, %rcx
        xorl    %ebp, %ebp
        movq    0x110(%rsp), %rdx
        mulxq   0xf0(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    0x100(%rsp), %rdx
        mulxq   0x108(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x110(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x118(%rsp), %rax, %rdx
        adcxq   %rax, %r15
        adoxq   %rdx, %rcx
        movq    0x118(%rsp), %rdx
        mulxq   0x110(%rsp), %rbx, %rbp
        mulxq   0x108(%rsp), %rax, %rdx
        adcxq   %rax, %rcx
        adoxq   %rdx, %rbx
        movl    $0x0, %eax
        adcxq   %rax, %rbx
        adoxq   %rax, %rbp
        adcq    %rax, %rbp
        xorq    %rax, %rax
        movq    0xf0(%rsp), %rdx
        mulxq   0xf0(%rsp), %r8, %rax
        adcxq   %r9, %r9
        adoxq   %rax, %r9
        movq    0xf8(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x100(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x108(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %r15, %r15
        adoxq   %rdx, %r15
        movq    0x110(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    0x118(%rsp), %rdx
        mulxq   %rdx, %rax, %rdi
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        movl    $0x0, %eax
        adcxq   %rax, %rdi
        adoxq   %rax, %rdi
        movq    %rbx, 0xc0(%rsp)
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r8, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r8
        addq    %rbx, %rax
        adcq    %rdx, %r8
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r9
        sbbq    %r8, %r10
        sbbq    %rbx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rdx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r9, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r9
        addq    %rbx, %rax
        adcq    %rdx, %r9
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r10
        sbbq    %r9, %r11
        sbbq    %rbx, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rdx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r10, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r10
        addq    %rbx, %rax
        adcq    %rdx, %r10
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r11
        sbbq    %r10, %r12
        sbbq    %rbx, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rdx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r11, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r11
        addq    %rbx, %rax
        adcq    %rdx, %r11
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r12
        sbbq    %r11, %r13
        sbbq    %rbx, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rdx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r12, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r12
        addq    %rbx, %rax
        adcq    %rdx, %r12
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r13
        sbbq    %r12, %r8
        sbbq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rdx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r13, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r13
        addq    %rbx, %rax
        adcq    %rdx, %r13
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r8
        sbbq    %r13, %r9
        sbbq    %rbx, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rdx, %r13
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
        movabsq $0xffffffff, %r8
        subq    0x120(%rsp), %r8
        movabsq $0xffffffff00000000, %r9
        sbbq    0x128(%rsp), %r9
        movq    $0xfffffffffffffffe, %r10
        sbbq    0x130(%rsp), %r10
        movq    $0xffffffffffffffff, %r11
        sbbq    0x138(%rsp), %r11
        movq    $0xffffffffffffffff, %r12
        sbbq    0x140(%rsp), %r12
        movq    $0xffffffffffffffff, %r13
        sbbq    0x148(%rsp), %r13
        movq    $0x9, %rdx
        mulxq   %r8, %r8, %rax
        mulxq   %r9, %r9, %rcx
        addq    %rax, %r9
        mulxq   %r10, %r10, %rax
        adcq    %rcx, %r10
        mulxq   %r11, %r11, %rcx
        adcq    %rax, %r11
        mulxq   %r12, %r12, %rax
        adcq    %rcx, %r12
        mulxq   %r13, %r13, %r14
        adcq    %rax, %r13
        adcq    $0x1, %r14
        xorl    %ecx, %ecx
        movq    $0xc, %rdx
        mulxq   0x90(%rsp), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x98(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0xa0(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0xa8(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0xb0(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0xb8(%rsp), %rax, %rdx
        adcxq   %rax, %r13
        adoxq   %r14, %rdx
        adcxq   %rcx, %rdx
        xorq    %rcx, %rcx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        movl    $0xffffffff, %eax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        adcxq   %rdx, %r10
        movl    $0x0, %eax
        movl    $0x0, %ecx
        adoxq   %rax, %rax
        adcq    %rax, %r11
        adcq    %rcx, %r12
        adcq    %rcx, %r13
        adcq    %rcx, %rcx
        subq    $0x1, %rcx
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
        movq    0x30(%rsp), %rdx
        mulxq   0x38(%rsp), %r9, %r10
        mulxq   0x48(%rsp), %r11, %r12
        mulxq   0x58(%rsp), %r13, %r14
        movq    0x48(%rsp), %rdx
        mulxq   0x50(%rsp), %r15, %rcx
        xorl    %ebp, %ebp
        movq    0x40(%rsp), %rdx
        mulxq   0x30(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x38(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x38(%rsp), %rdx
        mulxq   0x48(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x50(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x58(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rcx
        adcq    %rbp, %rcx
        xorl    %ebp, %ebp
        movq    0x50(%rsp), %rdx
        mulxq   0x30(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    0x40(%rsp), %rdx
        mulxq   0x48(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x50(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x58(%rsp), %rax, %rdx
        adcxq   %rax, %r15
        adoxq   %rdx, %rcx
        movq    0x58(%rsp), %rdx
        mulxq   0x50(%rsp), %rbx, %rbp
        mulxq   0x48(%rsp), %rax, %rdx
        adcxq   %rax, %rcx
        adoxq   %rdx, %rbx
        movl    $0x0, %eax
        adcxq   %rax, %rbx
        adoxq   %rax, %rbp
        adcq    %rax, %rbp
        xorq    %rax, %rax
        movq    0x30(%rsp), %rdx
        mulxq   0x30(%rsp), %r8, %rax
        adcxq   %r9, %r9
        adoxq   %rax, %r9
        movq    0x38(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x40(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x48(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %r15, %r15
        adoxq   %rdx, %r15
        movq    0x50(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    0x58(%rsp), %rdx
        mulxq   %rdx, %rax, %rdi
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        movl    $0x0, %eax
        adcxq   %rax, %rdi
        adoxq   %rax, %rdi
        movq    %rbx, 0xc0(%rsp)
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r8, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r8
        addq    %rbx, %rax
        adcq    %rdx, %r8
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r9
        sbbq    %r8, %r10
        sbbq    %rbx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rdx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r9, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r9
        addq    %rbx, %rax
        adcq    %rdx, %r9
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r10
        sbbq    %r9, %r11
        sbbq    %rbx, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rdx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r10, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r10
        addq    %rbx, %rax
        adcq    %rdx, %r10
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r11
        sbbq    %r10, %r12
        sbbq    %rbx, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rdx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r11, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r11
        addq    %rbx, %rax
        adcq    %rdx, %r11
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r12
        sbbq    %r11, %r13
        sbbq    %rbx, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rdx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r12, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r12
        addq    %rbx, %rax
        adcq    %rdx, %r12
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r13
        sbbq    %r12, %r8
        sbbq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rdx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r13, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r13
        addq    %rbx, %rax
        adcq    %rdx, %r13
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r8
        sbbq    %r13, %r9
        sbbq    %rbx, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rdx, %r13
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
        movq    0x60(%rsp), %rdx
        xorl    %r15d, %r15d
        mulxq   0x120(%rsp), %r8, %r9
        mulxq   0x128(%rsp), %rbx, %r10
        addq    %rbx, %r9
        mulxq   0x130(%rsp), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0x138(%rsp), %rbx, %r12
        adcq    %rbx, %r11
        mulxq   0x140(%rsp), %rbx, %r13
        adcq    %rbx, %r12
        mulxq   0x148(%rsp), %rbx, %r14
        adcq    %rbx, %r13
        adcq    %r15, %r14
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r8, %rbx
        adcq    %r8, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rbx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rdx
        addq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x68(%rsp), %rdx
        xorl    %r8d, %r8d
        mulxq   0x120(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x128(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x130(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x138(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x140(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r8, %r15
        mulxq   0x148(%rsp), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r8, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r9, %rbx
        adcq    %r9, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rbx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rdx
        addq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x70(%rsp), %rdx
        xorl    %r9d, %r9d
        mulxq   0x120(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x128(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x130(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x138(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x140(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adoxq   %r9, %r8
        mulxq   0x148(%rsp), %rax, %rbx
        adcq    %rax, %r15
        adcq    %rbx, %r8
        adcq    %r9, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r10, %rbx
        adcq    %r10, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rbx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rdx
        addq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x78(%rsp), %rdx
        xorl    %r10d, %r10d
        mulxq   0x120(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x128(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x130(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x138(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x140(%rsp), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        adoxq   %r10, %r9
        mulxq   0x148(%rsp), %rax, %rbx
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %r10, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r11, %rbx
        adcq    %r11, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rbx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rdx
        addq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x80(%rsp), %rdx
        xorl    %r11d, %r11d
        mulxq   0x120(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x128(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x130(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x138(%rsp), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x140(%rsp), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        adoxq   %r11, %r10
        mulxq   0x148(%rsp), %rax, %rbx
        adcq    %rax, %r9
        adcq    %rbx, %r10
        adcq    %r11, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r12, %rbx
        adcq    %r12, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rbx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rdx
        addq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x88(%rsp), %rdx
        xorl    %r12d, %r12d
        mulxq   0x120(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x128(%rsp), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x130(%rsp), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x138(%rsp), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x140(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        adoxq   %r12, %r11
        mulxq   0x148(%rsp), %rax, %rbx
        adcq    %rax, %r10
        adcq    %rbx, %r11
        adcq    %r12, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r13, %rbx
        adcq    %r13, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rbx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rdx
        addq    %rdx, %r11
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
        movq    0xb8(%rsp), %rdx
        movq    %rdx, %r13
        shrq    $0x3e, %rdx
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
        addq    $0x1, %rdx
        subq    0x120(%rsp), %r8
        sbbq    0x128(%rsp), %r9
        sbbq    0x130(%rsp), %r10
        sbbq    0x138(%rsp), %r11
        sbbq    0x140(%rsp), %r12
        sbbq    0x148(%rsp), %r13
        sbbq    $0x0, %rdx
        xorq    %rcx, %rcx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        movl    $0xffffffff, %eax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        adcxq   %rdx, %r10
        movl    $0x0, %eax
        movl    $0x0, %ecx
        adoxq   %rax, %rax
        adcq    %rax, %r11
        adcq    %rcx, %r12
        adcq    %rcx, %r13
        adcq    %rcx, %rcx
        subq    $0x1, %rcx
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
        xorl    %ecx, %ecx
        movq    $0x3, %rdx
        mulxq   0xf0(%rsp), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0xf8(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x100(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x108(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x110(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x118(%rsp), %rax, %rdx
        adcxq   %rax, %r13
        adoxq   %r14, %rdx
        adcxq   %rcx, %rdx
        xorq    %rcx, %rcx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        movl    $0xffffffff, %eax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        adcxq   %rdx, %r10
        movl    $0x0, %eax
        movl    $0x0, %ecx
        adoxq   %rax, %rax
        adcq    %rax, %r11
        adcq    %rcx, %r12
        adcq    %rcx, %r13
        adcq    %rcx, %rcx
        subq    $0x1, %rcx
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjmixadd)

Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjmixadd:
        CFI_START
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
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0x30(%rcx), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x128(%rsp), %rcx
        leaq    (%rcx), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0x30(%rsp), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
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
        leaq    0x90(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    (%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x120(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0x60(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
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
        leaq    0x60(%rsi), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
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
        leaq    0x30(%rsi), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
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
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_p384_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_p384:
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
        jmp     Lp384_montjscalarmuldouble_VARIABLE_TIME_inv_midloop
Lp384_montjscalarmuldouble_VARIABLE_TIME_inv_loop:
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
Lp384_montjscalarmuldouble_VARIABLE_TIME_inv_midloop:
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
        jne     Lp384_montjscalarmuldouble_VARIABLE_TIME_inv_loop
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        movq    (%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %r8, %r9
        mulxq   0x8(%rsi), %rbx, %r10
        addq    %rbx, %r9
        mulxq   0x10(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0x18(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        mulxq   0x20(%rsi), %rbx, %r13
        adcq    %rbx, %r12
        mulxq   0x28(%rsi), %rbx, %r14
        adcq    %rbx, %r13
        adcq    %r15, %r14
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r8, %rbx
        adcq    %r8, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rbx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %rdx
        addq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x8(%rcx), %rdx
        xorl    %r8d, %r8d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r8, %r15
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r8, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r9, %rbx
        adcq    %r9, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r10
        sbbq    %rbx, %r11
        sbbq    %rbp, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rdx
        addq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x10(%rcx), %rdx
        xorl    %r9d, %r9d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adoxq   %r9, %r8
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r15
        adcq    %rbx, %r8
        adcq    %r9, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r10, %rbx
        adcq    %r10, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r11
        sbbq    %rbx, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %rdx
        addq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x18(%rcx), %rdx
        xorl    %r10d, %r10d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        adoxq   %r10, %r9
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %r10, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r11, %rbx
        adcq    %r11, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r12
        sbbq    %rbx, %r13
        sbbq    %rbp, %r14
        sbbq    $0x0, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %rdx
        addq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rcx), %rdx
        xorl    %r11d, %r11d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        adoxq   %r11, %r10
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r9
        adcq    %rbx, %r10
        adcq    %r11, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r12, %rbx
        adcq    %r12, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r13
        sbbq    %rbx, %r14
        sbbq    %rbp, %r15
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %rdx
        addq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x28(%rcx), %rdx
        xorl    %r12d, %r12d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        adoxq   %r12, %r11
        mulxq   0x28(%rsi), %rax, %rbx
        adcq    %rax, %r10
        adcq    %rbx, %r11
        adcq    %r12, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rbx, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %r13, %rbx
        adcq    %r13, %rax
        adcq    %rdx, %rbx
        adcl    %ebp, %ebp
        subq    %rax, %r14
        sbbq    %rbx, %r15
        sbbq    %rbp, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %rdx
        addq    %rdx, %r11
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    (%rsi), %rdx
        mulxq   0x8(%rsi), %r9, %r10
        mulxq   0x18(%rsi), %r11, %r12
        mulxq   0x28(%rsi), %r13, %r14
        movq    0x18(%rsi), %rdx
        mulxq   0x20(%rsi), %r15, %rcx
        xorl    %ebp, %ebp
        movq    0x10(%rsi), %rdx
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x8(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rcx
        adcq    %rbp, %rcx
        xorl    %ebp, %ebp
        movq    0x20(%rsi), %rdx
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    0x10(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x28(%rsi), %rax, %rdx
        adcxq   %rax, %r15
        adoxq   %rdx, %rcx
        movq    0x28(%rsi), %rdx
        mulxq   0x20(%rsi), %rbx, %rbp
        mulxq   0x18(%rsi), %rax, %rdx
        adcxq   %rax, %rcx
        adoxq   %rdx, %rbx
        movl    $0x0, %eax
        adcxq   %rax, %rbx
        adoxq   %rax, %rbp
        adcq    %rax, %rbp
        xorq    %rax, %rax
        movq    (%rsi), %rdx
        mulxq   (%rsi), %r8, %rax
        adcxq   %r9, %r9
        adoxq   %rax, %r9
        movq    0x8(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x10(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x18(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %r15, %r15
        adoxq   %rdx, %r15
        movq    0x20(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    0x28(%rsi), %rdx
        mulxq   %rdx, %rax, %rsi
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        movl    $0x0, %eax
        adcxq   %rax, %rsi
        adoxq   %rax, %rsi
        movq    %rbx, (%rdi)
        movq    %r8, %rdx
        shlq    $0x20, %rdx
        addq    %r8, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r8, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r8
        addq    %rbx, %rax
        adcq    %rdx, %r8
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r9
        sbbq    %r8, %r10
        sbbq    %rbx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        movq    %rdx, %r8
        sbbq    $0x0, %r8
        movq    %r9, %rdx
        shlq    $0x20, %rdx
        addq    %r9, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r9, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r9
        addq    %rbx, %rax
        adcq    %rdx, %r9
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r10
        sbbq    %r9, %r11
        sbbq    %rbx, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r8
        movq    %rdx, %r9
        sbbq    $0x0, %r9
        movq    %r10, %rdx
        shlq    $0x20, %rdx
        addq    %r10, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r10, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r10
        addq    %rbx, %rax
        adcq    %rdx, %r10
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r11
        sbbq    %r10, %r12
        sbbq    %rbx, %r13
        sbbq    $0x0, %r8
        sbbq    $0x0, %r9
        movq    %rdx, %r10
        sbbq    $0x0, %r10
        movq    %r11, %rdx
        shlq    $0x20, %rdx
        addq    %r11, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r11, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r11
        addq    %rbx, %rax
        adcq    %rdx, %r11
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r12
        sbbq    %r11, %r13
        sbbq    %rbx, %r8
        sbbq    $0x0, %r9
        sbbq    $0x0, %r10
        movq    %rdx, %r11
        sbbq    $0x0, %r11
        movq    %r12, %rdx
        shlq    $0x20, %rdx
        addq    %r12, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r12, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r12
        addq    %rbx, %rax
        adcq    %rdx, %r12
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r13
        sbbq    %r12, %r8
        sbbq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    $0x0, %r11
        movq    %rdx, %r12
        sbbq    $0x0, %r12
        movq    %r13, %rdx
        shlq    $0x20, %rdx
        addq    %r13, %rdx
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %r13, %rax
        movl    $0xffffffff, %ebx
        mulxq   %rbx, %rbx, %r13
        addq    %rbx, %rax
        adcq    %rdx, %r13
        movl    $0x0, %ebx
        adcq    %rbx, %rbx
        subq    %rax, %r8
        sbbq    %r13, %r9
        sbbq    %rbx, %r10
        sbbq    $0x0, %r11
        sbbq    $0x0, %r12
        movq    %rdx, %r13
        sbbq    $0x0, %r13
        movq    (%rdi), %rbx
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_bignum_montsqr_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y, both in Montgomery form (6 little-endian
// words each), 3072 bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table), 3072
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

        .balign 16
S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_table):

// 1 * G

        .quad   0x3dd0756649c0b528, 0x20e378e2a0d6ce38
        .quad   0x879c3afc541b4d6e, 0x6454868459a30eff
        .quad   0x812ff723614ede2b, 0x4d3aadc2299e1513
        .quad   0x23043dad4b03a4fe, 0xa1bfa8bf7bb4a9ac
        .quad   0x8bade7562e83b050, 0xc6c3521968f4ffd9
        .quad   0xdd8002263969a840, 0x2b78abc25a15c5e9

// 3 * G

        .quad   0x05e4dbe6c1dc4073, 0xc54ea9fff04f779c
        .quad   0x6b2034e9a170ccf0, 0x3a48d732d51c6c3e
        .quad   0xe36f7e2d263aa470, 0xd283fe68e7c1c3ac
        .quad   0x7e284821c04ee157, 0x92d789a77ae0e36d
        .quad   0x132663c04ef67446, 0x68012d5ad2e1d0b4
        .quad   0xf6db68b15102b339, 0x465465fc983292af

// 5 * G

        .quad   0xbb595eba68f1f0df, 0xc185c0cbcc873466
        .quad   0x7f1eb1b5293c703b, 0x60db2cf5aacc05e6
        .quad   0xc676b987e2e8e4c6, 0xe1bb26b11d178ffb
        .quad   0x2b694ba07073fa21, 0x22c16e2e72f34566
        .quad   0x80b61b3101c35b99, 0x4b237faf982c0411
        .quad   0xe6c5944024de236d, 0x4db1c9d6e209e4a3

// 7 * G

        .quad   0xdf13b9d17d69222b, 0x4ce6415f874774b1
        .quad   0x731edcf8211faa95, 0x5f4215d1659753ed
        .quad   0xf893db589db2df55, 0x932c9f811c89025b
        .quad   0x0996b2207706a61e, 0x135349d5a8641c79
        .quad   0x65aad76f50130844, 0x0ff37c0401fff780
        .quad   0xf57f238e693b0706, 0xd90a16b6af6c9b3e

// 9 * G

        .quad   0x2f5d200e2353b92f, 0xe35d87293fd7e4f9
        .quad   0x26094833a96d745d, 0xdc351dc13cbfff3f
        .quad   0x26d464c6dad54d6a, 0x5cab1d1d53636c6a
        .quad   0xf2813072b18ec0b0, 0x3777e270d742aa2f
        .quad   0x27f061c7033ca7c2, 0xa6ecaccc68ead0d8
        .quad   0x7d9429f4ee69a754, 0xe770633431e8f5c6

// 11 * G

        .quad   0xc7708b19b68b8c7d, 0x4532077c44377aba
        .quad   0x0dcc67706cdad64f, 0x01b8bf56147b6602
        .quad   0xf8d89885f0561d79, 0x9c19e9fc7ba9c437
        .quad   0x764eb146bdc4ba25, 0x604fe46bac144b83
        .quad   0x3ce813298a77e780, 0x2e070f36fe9e682e
        .quad   0x41821d0c3a53287a, 0x9aa62f9f3533f918

// 13 * G

        .quad   0x9b7aeb7e75ccbdfb, 0xb25e28c5f6749a95
        .quad   0x8a7a8e4633b7d4ae, 0xdb5203a8d9c1bd56
        .quad   0xd2657265ed22df97, 0xb51c56e18cf23c94
        .quad   0xf4d394596c3d812d, 0xd8e88f1a87cae0c2
        .quad   0x789a2a48cf4d0fe3, 0xb7feac2dfec38d60
        .quad   0x81fdbd1c3b490ec3, 0x4617adb7cc6979e1

// 15 * G

        .quad   0x446ad8884709f4a9, 0x2b7210e2ec3dabd8
        .quad   0x83ccf19550e07b34, 0x59500917789b3075
        .quad   0x0fc01fd4eb085993, 0xfb62d26f4903026b
        .quad   0x2309cc9d6fe989bb, 0x61609cbd144bd586
        .quad   0x4b23d3a0de06610c, 0xdddc2866d898f470
        .quad   0x8733fc41400c5797, 0x5a68c6fed0bc2716

// 17 * G

        .quad   0x8903e1304b4a3cd0, 0x3ea4ea4c8ff1f43e
        .quad   0xe6fc3f2af655a10d, 0x7be3737d524ffefc
        .quad   0x9f6928555330455e, 0x524f166ee475ce70
        .quad   0x3fcc69cd6c12f055, 0x4e23b6ffd5b9c0da
        .quad   0x49ce6993336bf183, 0xf87d6d854a54504a
        .quad   0x25eb5df1b3c2677a, 0xac37986f55b164c9

// 19 * G

        .quad   0x82a2ed4abaa84c08, 0x22c4cc5f41a8c912
        .quad   0xca109c3b154aad5e, 0x23891298fc38538e
        .quad   0xb3b6639c539802ae, 0xfa0f1f450390d706
        .quad   0x46b78e5db0dc21d0, 0xa8c72d3cc3da2eac
        .quad   0x9170b3786ff2f643, 0x3f5a799bb67f30c3
        .quad   0x15d1dc778264b672, 0xa1d47b23e9577764

// 21 * G

        .quad   0x08265e510422ce2f, 0x88e0d496dd2f9e21
        .quad   0x30128aa06177f75d, 0x2e59ab62bd9ebe69
        .quad   0x1b1a0f6c5df0e537, 0xab16c626dac012b5
        .quad   0x8014214b008c5de7, 0xaa740a9e38f17bea
        .quad   0x262ebb498a149098, 0xb454111e8527cd59
        .quad   0x266ad15aacea5817, 0x21824f411353ccba

// 23 * G

        .quad   0xd1b4e74d12e3683b, 0x990ed20b569b8ef6
        .quad   0xb9d3dd25429c0a18, 0x1c75b8ab2a351783
        .quad   0x61e4ca2b905432f0, 0x80826a69eea8f224
        .quad   0x7fc33a6bec52abad, 0x0bcca3f0a65e4813
        .quad   0x7ad8a132a527cebe, 0xf0138950eaf22c7e
        .quad   0x282d2437566718c1, 0x9dfccb0de2212559

// 25 * G

        .quad   0x1e93722758ce3b83, 0xbb280dfa3cb3fb36
        .quad   0x57d0f3d2e2be174a, 0x9bd51b99208abe1e
        .quad   0x3809ab50de248024, 0xc29c6e2ca5bb7331
        .quad   0x9944fd2e61124f05, 0x83ccbc4e9009e391
        .quad   0x01628f059424a3cc, 0xd6a2f51dea8e4344
        .quad   0xda3e1a3d4cebc96e, 0x1fe6fb42e97809dc

// 27 * G

        .quad   0xa04482d2467d66e4, 0xcf1912934d78291d
        .quad   0x8e0d4168482396f9, 0x7228e2d5d18f14d0
        .quad   0x2f7e8d509c6a58fe, 0xe8ca780e373e5aec
        .quad   0x42aad1d61b68e9f8, 0x58a6d7f569e2f8f4
        .quad   0xd779adfe31da1bea, 0x7d26540638c85a85
        .quad   0x67e67195d44d3cdf, 0x17820a0bc5134ed7

// 29 * G

        .quad   0x019d6ac5d3021470, 0x25846b66780443d6
        .quad   0xce3c15ed55c97647, 0x3dc22d490e3feb0f
        .quad   0x2065b7cba7df26e4, 0xc8b00ae8187cea1f
        .quad   0x1a5284a0865dded3, 0x293c164920c83de2
        .quad   0xab178d26cce851b3, 0x8e6db10b404505fb
        .quad   0xf6f57e7190c82033, 0x1d2a1c015977f16c

// 31 * G

        .quad   0xa39c89317c8906a4, 0xb6e7ecdd9e821ee6
        .quad   0x2ecf8340f0df4fe6, 0xd42f7dc953c14965
        .quad   0x1afb51a3e3ba8285, 0x6c07c4040a3305d1
        .quad   0xdab83288127fc1da, 0xbc0a699b374c4b08
        .quad   0x402a9bab42eb20dd, 0xd7dd464f045a7a1c
        .quad   0x5b3d0d6d36beecc4, 0x475a3e756398a19d

// 33 * G

        .quad   0x61333a382fb3ba63, 0xdf330d9d5b943c86
        .quad   0xbbc7c7ee955ef3af, 0xda631fc160f09efb
        .quad   0x68af622641d5c400, 0xcc9e97a46c833e9d
        .quad   0x7fd73e8e3a625e76, 0x13bf6124c209e55e
        .quad   0x08467cea48b90b91, 0x8a416eb9bb6f0aba
        .quad   0x6fcc93a1b8c31072, 0xa7fd2b619057dad7

// 35 * G

        .quad   0x58a5b5433720ec9b, 0xbb3800d52d7c2fb4
        .quad   0x4a508620dde6bd0a, 0x65f16273a02583fd
        .quad   0x832bd8e34fc78523, 0xd6149f75e9417bc6
        .quad   0xfeb026e93deeb52a, 0x0ce18088a55e0956
        .quad   0x50018998988092a2, 0x22f19fab28f35eee
        .quad   0xac8a877f52ccd35c, 0xb13a8ad830e23f26

// 37 * G

        .quad   0x0202d57de44f61a3, 0x4027704bb5630ef2
        .quad   0xa129e2dff5b54a5d, 0xacb60a7597482b86
        .quad   0x9261ede87ef27114, 0x1eba28f3defc58b5
        .quad   0x6c91c0c98be5589e, 0x2f1643d514594bee
        .quad   0x2ea912435d2ca034, 0xb50649a894047d1f
        .quad   0x284fcbb5638ca337, 0xfa0e07b7fe85bf85

// 39 * G

        .quad   0x7d894f80506e0e42, 0xd984244a8e3d2c46
        .quad   0x6d7edf642b7f006f, 0x36a1cd6dde9b6230
        .quad   0xc9985040b76c0665, 0x587df4d6b89b1fc2
        .quad   0x4c0638476a71ae7a, 0x7b2b0ab3e8294747
        .quad   0x345c553ab53153b8, 0xb646e453436d9fe2
        .quad   0x1a95355f1cd60340, 0x2d7bc128074968fb

// 41 * G

        .quad   0xad148e87bca6d14c, 0x41dfd24d456a201e
        .quad   0x73a82933a80d68f3, 0x89746c8d852ca035
        .quad   0xe3bc778895fd71ae, 0x8764cd2cda92245d
        .quad   0xa2fe2c4782eb23e2, 0x5ac762e00f3c9d6e
        .quad   0x57860ce121646f31, 0xbdc9d6c34f9f589a
        .quad   0x679952c7d193272e, 0x82ea702eeb18f1c5

// 43 * G

        .quad   0x37fa935500846d44, 0x09112fc50578bc8c
        .quad   0xdad9f5b239c4943d, 0x7314f5f0416dbd86
        .quad   0x5cf095a901fefb56, 0x35178bad22dab393
        .quad   0xcf79fc1b36baf1a7, 0x1b7ee42d749e5498
        .quad   0xbce78aa9ede314bb, 0xaaf8e0f6bd0628df
        .quad   0xa974b09415cbf948, 0x8f3f1f63c9632b78

// 45 * G

        .quad   0xd4c411564fddda5b, 0xd4af65c673ad9112
        .quad   0xffe8e0bb39eb8f59, 0xb0040c0e8d6fcf13
        .quad   0x99e1c0c61f2bb599, 0x9c94c858b2ac3405
        .quad   0x8f8878d76eeed85d, 0x62b2f54351fcca3f
        .quad   0xeb3b44a9e5b56918, 0x16f96676b7234e93
        .quad   0x17477722bd2af19e, 0x42eb2979db83a485

// 47 * G

        .quad   0x6f888f7df0c668ca, 0x65c788785f0dc66c
        .quad   0xbfb185125f5b07a0, 0x780abff7d878acd0
        .quad   0x504f21b1570cf950, 0xea5b37c5da233371
        .quad   0x487ae8bd22437ed1, 0x9c701758249cf9b7
        .quad   0xf86562a898fb34ff, 0xdfeea1a265e0fc91
        .quad   0xeef006912e20fc23, 0xac9dfec7dfa72a8b

// 49 * G

        .quad   0xfa5c3aef697136c6, 0x8ea5af63a5ea6fb8
        .quad   0xa669156542e365a4, 0x47c56c115b6e3386
        .quad   0x1197832bcea03f56, 0x0b470bb250e4ea9e
        .quad   0x3113c74313b25712, 0x8d6c174ed2497d48
        .quad   0xfc4486ee49c9ebe8, 0x2487edd57f82bdd3
        .quad   0x771e64415b57be2f, 0x2d1cc518e28b2bdb

// 51 * G

        .quad   0x2c4ccac72070ac8d, 0x1947c0caec4a22b8
        .quad   0xa5e0fb598c5a78d9, 0x464ae8d241a84de7
        .quad   0x3dba16e9daaabc27, 0x16634a504f35cb3c
        .quad   0xadc18bf9b16ec84f, 0x324d067e7359dd35
        .quad   0xdaeac0c3570543f0, 0x0b2240003c887d36
        .quad   0xc69489e2373f1a0d, 0x518b047dcbaa0d97

// 53 * G

        .quad   0x3b1bddc6fbde49ef, 0xdaed7c268a0915cc
        .quad   0x0b0110610f0422a2, 0xcf485c74a7c54b16
        .quad   0x642ec4e615c3aae2, 0xa8ba8f10e0f383ea
        .quad   0x2a2054b495618501, 0xebec6442089efa8b
        .quad   0x5786a19a4e2fa83e, 0xd2c71ad139069963
        .quad   0xadc93d9a481765e2, 0xedf2e3eb7ecc9485

// 55 * G

        .quad   0xbcab5f60069f3367, 0xfd6622bc1718ec3c
        .quad   0xa4fb7867e3a142d6, 0x6078d8bf085faeb3
        .quad   0xfa5cbfda60f4554f, 0xb3fcd5d1690cd408
        .quad   0x4ebdee7d281f7884, 0x82af23aa180a63a7
        .quad   0x8de3107c3d079f61, 0x17c6b5cbbe2334f8
        .quad   0x6a91e73997d0fa06, 0x7460257314ceeed4

// 57 * G

        .quad   0xb14ba61cf97f865c, 0x73bae4c1694b8b0d
        .quad   0xa14967dfac4bbf62, 0x1e9dd1509bf446e0
        .quad   0xc052f3eb1c99ceef, 0x814d7fa07a78c189
        .quad   0xa101a483ab74b05d, 0x7788c258a1737b65
        .quad   0x0d60bab7e809a13c, 0x8f427bc473c81d5b
        .quad   0xd2e130552952c1fc, 0x0a823b9a4b26df63

// 59 * G

        .quad   0xaf467ce227bf64c9, 0xdfca6897f929974c
        .quad   0x64473b595c322738, 0x96a917cf1ed0e315
        .quad   0x3703435b0de64db9, 0x9ba039679267b646
        .quad   0xdf0c2aae3a522fbe, 0x41bdb741b335eff0
        .quad   0xaccf2edd7b059703, 0x6fb34b3028463cce
        .quad   0x96d9ba0bd9e3ca19, 0xff336f12504655c1

// 61 * G

        .quad   0x48da1fd3fc60a6e0, 0x54fb5a34222241e8
        .quad   0x6035e34f772ae080, 0x5ff77ff2332982d0
        .quad   0x2366467300fe51fd, 0xc93ea049ef6ba006
        .quad   0x6640f1177d381266, 0x394d32cd6ae9f4ac
        .quad   0xe6a7885370d303eb, 0x0dda19ffe5275767
        .quad   0xb0a6c77201466d23, 0xc4cc11451fc69829

// 63 * G

        .quad   0xc5c0e6d7aaed89c0, 0x6ce8ead6149a1896
        .quad   0x7a50f7458c949f8f, 0xcd7e35f76e2b71aa
        .quad   0xf6159e519a049f7a, 0x1c9bf0b0f1e52d1e
        .quad   0x3bb6c1f518202c80, 0x8d3a5f621ecd7b1a
        .quad   0x3bb034e888d17f19, 0xdc89bd4997d4048d
        .quad   0xf5af7b8e3735df22, 0x52bb3712a0a689e8
