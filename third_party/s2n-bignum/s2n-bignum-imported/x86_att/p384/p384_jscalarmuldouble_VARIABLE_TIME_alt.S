// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-384, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[6], point[18], bscalar[6]; output res[18]
//
// extern void p384_jscalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18],
//    const uint64_t bscalar[static 6]);
//
// Input and output points are assumed to be in Jacobian form, as for
// p384_jscalarmul_alt: each point argument is a triple (x,y,z) representing
// the affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. The coordinates are in the usual
// (non-Montgomery) form; the Montgomery-domain analog is
// p384_montjscalarmuldouble_VARIABLE_TIME_alt.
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



        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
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

S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt):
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
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_standard)
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_standard:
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
        leaq    S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt_table)(%rip), gtab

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

// Set the first Jacobian table entry to the point, or to G with z = 1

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
        movq    $0x0000000000000001, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+96(%rsp)
        movq    104(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+104(%rsp)
        movq    112(%rdx), %r8
        cmovzq  %rax, %r8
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
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode)

        leaq    DIGG(%rsp), %rdi
        leaq    SCALARG(%rsp), %rsi
        movl    $7, %edx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_384, none of these additions is exceptional.

        leaq    TMP(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)

        leaq    JTAB+JACSIZE*1(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        leaq    JTAB+JACSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        leaq    JTAB+JACSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        leaq    JTAB+JACSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        leaq    JTAB+JACSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        leaq    JTAB+JACSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        leaq    JTAB+JACSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (modular multiplications).

        leaq    PRODZ(%rsp), %rdi
        leaq    JTAB+2*NUMSIZE(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p384)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 7

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 6

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 5

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 4

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 3

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 2

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 1

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*1(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 0

        leaq    INVZ2(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ATAB+NUMSIZE(%rsp), %rdi
        leaq    JTAB+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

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

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)

        movzbl (digq,j), %esi
        testl   %esi, %esi
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_alt_skipq
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        leaq    ATAB(%rsp), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzbl (digg,j), %esi
        testl   %esi, %esi
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_alt_skipg
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    gtab, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_skipg:

        subq    $1, j
        jnc     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_mainloop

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
S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode:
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
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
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
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode)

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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk:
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
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        movq    TMP_C+96(%rsp), %rax
        orq     TMP_C+104(%rsp), %rax
        orq     TMP_C+112(%rsp), %rax
        orq     TMP_C+120(%rsp), %rax
        orq     TMP_C+128(%rsp), %rax
        orq     TMP_C+136(%rsp), %rax
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        leaq    ZZ2_C(%rsp), %rdi
        leaq    ACC_C+96(%rsp), %rsi
        leaq    ACC_C+96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ZZ3_C(%rsp), %rdi
        leaq    ZZ2_C(%rsp), %rsi
        leaq    ACC_C+96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        leaq    ZZ2_C(%rsp), %rdi
        leaq    TABENT_C+48(%rsp), %rsi
        leaq    ZZ3_C(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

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
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        leaq    ACC_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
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

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

// Local copies of subroutines. The point operations p384_jadd_alt,
// p384_jdouble_alt and p384_jmixadd_alt are the library code with each field
// multiplication and squaring done by a call of the local copy of
// bignum_mul_p384_alt or bignum_sqr_p384_alt, followed by a reload of the
// pointers that the call overwrites; the other subroutines are complete
// clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(408)
        movq    %rsi, 0x150(%rsp)
        movq    %rdx, 0x158(%rsp)
        movq    %rdi, 0x190(%rsp)
        movq    0x158(%rsp), %rsi
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rsi), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    0x60(%rcx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rcx), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        leaq    0x90(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x158(%rsp), %rcx
        leaq    (%rcx), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rsp), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0xf0(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0xf8(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x100(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x108(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x110(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x118(%rsp), %r11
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
        leaq    0x60(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x60(%rsp), %rax
        subq    0x30(%rsp), %rax
        movq    0x68(%rsp), %rdx
        sbbq    0x38(%rsp), %rdx
        movq    0x70(%rsp), %r8
        sbbq    0x40(%rsp), %r8
        movq    0x78(%rsp), %r9
        sbbq    0x48(%rsp), %r9
        movq    0x80(%rsp), %r10
        sbbq    0x50(%rsp), %r10
        movq    0x88(%rsp), %r11
        sbbq    0x58(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x60(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x68(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x70(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x78(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x80(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x88(%rsp)
        leaq    0x90(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x120(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0xf0(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x120(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0x128(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x130(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x138(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x140(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x148(%rsp), %r11
        sbbq    0xe8(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x120(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x128(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x130(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x138(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x140(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x148(%rsp)
        movq    0x90(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0x98(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0xa0(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0xa8(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0xb0(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0xb8(%rsp), %r11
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
        movq    0x120(%rsp), %rax
        subq    0x90(%rsp), %rax
        movq    0x128(%rsp), %rdx
        sbbq    0x98(%rsp), %rdx
        movq    0x130(%rsp), %r8
        sbbq    0xa0(%rsp), %r8
        movq    0x138(%rsp), %r9
        sbbq    0xa8(%rsp), %r9
        movq    0x140(%rsp), %r10
        sbbq    0xb0(%rsp), %r10
        movq    0x148(%rsp), %r11
        sbbq    0xb8(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x120(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x128(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x130(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x138(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x140(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x148(%rsp)
        movq    0x150(%rsp), %rsi
        leaq    0x60(%rsi), %rdx
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rsp), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0xc0(%rsp), %rax
        subq    0x120(%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0x128(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0x130(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0x138(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0x140(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0x148(%rsp), %r11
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
        leaq    0x60(%rcx), %rdx
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0xc0(%rsp), %rax
        subq    0xf0(%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0xf8(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0x100(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0x108(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0x110(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0x118(%rsp), %r11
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
        movq    0x190(%rsp), %rdi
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
        cmovzq  (%rsp), %r8
        cmovzq  0x8(%rsp), %r9
        cmovzq  0x10(%rsp), %r10
        cmovzq  0x18(%rsp), %r11
        cmovzq  0x20(%rsp), %rbx
        cmovzq  0x28(%rsp), %rbp
        movq    %r8, (%rsp)
        movq    %r9, 0x8(%rsp)
        movq    %r10, 0x10(%rsp)
        movq    %r11, 0x18(%rsp)
        movq    %rbx, 0x20(%rsp)
        movq    %rbp, 0x28(%rsp)
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        movq    0x120(%rsp), %r8
        cmovbq  (%rsi), %r8
        cmovnbe (%rcx), %r8
        movq    0x128(%rsp), %r9
        cmovbq  0x8(%rsi), %r9
        cmovnbe 0x8(%rcx), %r9
        movq    0x130(%rsp), %r10
        cmovbq  0x10(%rsi), %r10
        cmovnbe 0x10(%rcx), %r10
        movq    0x138(%rsp), %r11
        cmovbq  0x18(%rsi), %r11
        cmovnbe 0x18(%rcx), %r11
        movq    0x140(%rsp), %rbx
        cmovbq  0x20(%rsi), %rbx
        cmovnbe 0x20(%rcx), %rbx
        movq    0x148(%rsp), %rbp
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
        movq    (%rsp), %r8
        movq    0x8(%rsp), %r9
        movq    0x10(%rsp), %r10
        movq    0x18(%rsp), %r11
        movq    0x20(%rsp), %rbx
        movq    0x28(%rsp), %rbp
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
        CFI_INC_RSP(408)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(408)
        movq    %rdi, 0x150(%rsp)
        movq    %rsi, 0x188(%rsp)
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x188(%rsp), %rsi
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
        movq    %rax, 0x30(%rsp)
        sbbq    %rdx, %rcx
        movq    %rcx, 0x38(%rsp)
        sbbq    %rbx, %r8
        movq    %r8, 0x40(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x48(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x50(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x58(%rsp)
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
        movq    %rax, 0x60(%rsp)
        adcq    %rdx, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    %rbx, %r8
        movq    %r8, 0x70(%rsp)
        adcq    $0x0, %r9
        movq    %r9, 0x78(%rsp)
        adcq    $0x0, %r10
        movq    %r10, 0x80(%rsp)
        adcq    $0x0, %r11
        movq    %r11, 0x88(%rsp)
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
        movq    %rax, 0x90(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x98(%rsp)
        sbbq    %rax, %rax
        andq    %rbx, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xa0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xa8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xb0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xb8(%rsp)
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x188(%rsp), %rsi
        leaq    0x90(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x188(%rsp), %rsi
        leaq    0xc0(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    (%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x188(%rsp), %rsi
        leaq    0xf0(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x188(%rsp), %rsi
        leaq    0x30(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x188(%rsp), %rsi
        movq    $0x00000000ffffffff, %r9
        subq    0xf0(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    0xf8(%rsp), %r10
        movq    $0xfffffffffffffffe, %r11
        sbbq    0x100(%rsp), %r11
        movq    $0xffffffffffffffff, %r12
        sbbq    0x108(%rsp), %r12
        movq    $0xffffffffffffffff, %r13
        sbbq    0x110(%rsp), %r13
        movq    $0xffffffffffffffff, %r14
        sbbq    0x118(%rsp), %r14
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
        movq    %r8, 0xf0(%rsp)
        sbbq    %rdx, %r9
        movq    %r9, 0xf8(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0x100(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x108(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x110(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x118(%rsp)
        movq    0x30(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x38(%rsp), %rdx
        sbbq    0x8(%rsp), %rdx
        movq    0x40(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x48(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movq    0x50(%rsp), %r10
        sbbq    0x20(%rsp), %r10
        movq    0x58(%rsp), %r11
        sbbq    0x28(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %ebx
        andq    %rbx, %rcx
        xorq    %rbx, %rbx
        subq    %rcx, %rbx
        subq    %rbx, %rax
        movq    %rax, 0x30(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x38(%rsp)
        sbbq    %rax, %rax
        andq    %rbx, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x40(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x48(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x50(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x58(%rsp)
        leaq    0x120(%rsp), %rdi
        leaq    0xc0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x188(%rsp), %rsi
        leaq    0x60(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x188(%rsp), %rsi
        movq    0x150(%rsp), %rdi
        movq    0x30(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0x38(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x40(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x48(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x50(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x58(%rsp), %r11
        sbbq    0xe8(%rsp), %r11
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
        subq    0xf0(%rsp), %r8
        sbbq    0xf8(%rsp), %r9
        sbbq    0x100(%rsp), %r10
        sbbq    0x108(%rsp), %r11
        sbbq    0x110(%rsp), %r12
        sbbq    0x118(%rsp), %r13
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
        movq    $0x00000000ffffffff, %r8
        subq    0x120(%rsp), %r8
        movq    $0xffffffff00000000, %r9
        sbbq    0x128(%rsp), %r9
        movq    $0xfffffffffffffffe, %r10
        sbbq    0x130(%rsp), %r10
        movq    $0xffffffffffffffff, %r11
        sbbq    0x138(%rsp), %r11
        movq    $0xffffffffffffffff, %r12
        sbbq    0x140(%rsp), %r12
        movq    $0xffffffffffffffff, %r13
        sbbq    0x148(%rsp), %r13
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
        movq    0x60(%rsp), %rax
        mulq    %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %rbx, %rbx
        movq    0x68(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rbx, %rbx
        movq    0x70(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbx, %rbx
        movq    0x78(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rbx, %rbx
        movq    0x80(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rbx, %rbx
        movq    0x88(%rsp), %rax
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
        CFI_INC_RSP(408)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jmixadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jmixadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(360)
        movq    %rsi, 0x120(%rsp)
        movq    %rdx, 0x128(%rsp)
        movq    %rdi, 0x160(%rsp)
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0x30(%rcx), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x128(%rsp), %rcx
        leaq    (%rcx), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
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
        leaq    0x30(%rsp), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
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
        leaq    (%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x120(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0x60(%rsp), %rdx
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0xc0(%rsp), %rax
        subq    0xf0(%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0xf8(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0x100(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0x108(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0x110(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0x118(%rsp), %r11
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
        movq    (%rsp), %rax
        subq    0xf0(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0xf8(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x100(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x108(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x110(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x118(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x60(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x68(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x70(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x78(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x80(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x88(%rsp)
        movq    0x120(%rsp), %rsi
        leaq    0x60(%rsi), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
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
        movq    0xf0(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0xf8(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x100(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x108(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x110(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x118(%rsp), %r11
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
        movq    0x120(%rsp), %rsi
        leaq    0x30(%rsi), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0xf0(%rsp), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0xf0(%rsp), %rax
        subq    0x60(%rsp), %rax
        movq    0xf8(%rsp), %rdx
        sbbq    0x68(%rsp), %rdx
        movq    0x100(%rsp), %r8
        sbbq    0x70(%rsp), %r8
        movq    0x108(%rsp), %r9
        sbbq    0x78(%rsp), %r9
        movq    0x110(%rsp), %r10
        sbbq    0x80(%rsp), %r10
        movq    0x118(%rsp), %r11
        sbbq    0x88(%rsp), %r11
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
        movq    0x160(%rsp), %rdi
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
        movq    0xc0(%rsp), %r8
        cmovzq  %rax, %r8
        movq    0x8(%rcx), %rax
        movq    0xc8(%rsp), %r9
        cmovzq  %rax, %r9
        movq    0x10(%rcx), %rax
        movq    0xd0(%rsp), %r10
        cmovzq  %rax, %r10
        movq    0x18(%rcx), %rax
        movq    0xd8(%rsp), %r11
        cmovzq  %rax, %r11
        movq    0x20(%rcx), %rax
        movq    0xe0(%rsp), %rbx
        cmovzq  %rax, %rbx
        movq    0x28(%rcx), %rax
        movq    0xe8(%rsp), %rbp
        cmovzq  %rax, %rbp
        movq    0x30(%rcx), %rax
        movq    0xf0(%rsp), %r12
        cmovzq  %rax, %r12
        movq    0x38(%rcx), %rax
        movq    0xf8(%rsp), %r13
        cmovzq  %rax, %r13
        movq    0x40(%rcx), %rax
        movq    0x100(%rsp), %r14
        cmovzq  %rax, %r14
        movq    0x48(%rcx), %rax
        movq    0x108(%rsp), %r15
        cmovzq  %rax, %r15
        movq    0x50(%rcx), %rax
        movq    0x110(%rsp), %rdx
        cmovzq  %rax, %rdx
        movq    0x58(%rcx), %rax
        movq    0x118(%rsp), %rcx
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
        movq    0x90(%rsp), %r8
        movq    0x98(%rsp), %r9
        movq    0xa0(%rsp), %r10
        movq    0xa8(%rsp), %r11
        movq    0xb0(%rsp), %rbx
        movq    0xb8(%rsp), %rbp
        movl    $1, %eax
        cmovzq  %rax, %r8
        movl    $0, %eax
        cmovzq  %rax, %r9
        cmovzq  %rax, %r10
        cmovzq  %rax, %r11
        cmovzq  %rax, %rbx
        cmovzq  %rax, %rbp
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p384:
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
        movl    $0x800, %ecx
        movq    %rax, 0xc0(%rsp)
        movq    %rcx, 0xc8(%rsp)
        movq    %rax, 0xd0(%rsp)
        movq    %rax, 0xd8(%rsp)
        movq    %rax, 0xe0(%rsp)
        movq    %rax, 0xe8(%rsp)
        movq    $0xf,  0x110(%rsp)
        movq    $0x1,  0x118(%rsp)
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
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
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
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
        jne     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)
        movq    %rdx, %rcx
        movq    (%rsi), %rax
        mulq     (%rcx)
        movq    %rax, (%rsp)
        movq    %rdx, %rbx
        xorl    %ebp, %ebp
        xorl    %r14d, %r14d
        movq    (%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    %r14, %r14
        movq    0x8(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0x0, %r14
        movq    %rbx, 0x8(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r14
        adcq    %rbx, %rbx
        movq    0x8(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r14
        adcq    $0x0, %rbx
        movq    0x10(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r14
        adcq    $0x0, %rbx
        movq    %rbp, 0x10(%rsp)
        xorl    %ebp, %ebp
        movq    (%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %rbx
        adcq    %rbp, %rbp
        movq    0x8(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %rbx
        adcq    $0x0, %rbp
        movq    0x10(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %rbx
        adcq    $0x0, %rbp
        movq    0x18(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r14
        adcq    %rdx, %rbx
        adcq    $0x0, %rbp
        movq    %r14, 0x18(%rsp)
        xorl    %r8d, %r8d
        movq    (%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    %r8, %r8
        movq    0x8(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0x0, %r8
        movq    0x10(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0x0, %r8
        movq    0x18(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0x0, %r8
        movq    0x20(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0x0, %r8
        movq    %rbx, 0x20(%rsp)
        xorl    %r9d, %r9d
        movq    (%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    %r9, %r9
        movq    0x8(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x10(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x18(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x20(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0x28(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    %rbp, 0x28(%rsp)
        xorl    %r10d, %r10d
        movq    0x8(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %r10, %r10
        movq    0x10(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x18(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x20(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x28(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        xorl    %r11d, %r11d
        movq    0x10(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    0x18(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x20(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0x28(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        xorl    %r12d, %r12d
        movq    0x18(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x20(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x28(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorl    %r13d, %r13d
        movq    0x20(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x28(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x28(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r9, %rbx
        shldq   $0x20, %r8, %rbx
        movq    %r10, %rcx
        shldq   $0x20, %r9, %rcx
        movq    %r11, %rdx
        shldq   $0x20, %r10, %rdx
        movq    %r12, %rbp
        shldq   $0x20, %r11, %rbp
        movq    %r13, %rsi
        shldq   $0x20, %r12, %rsi
        movq    %r13, %r14
        shrq    $0x20, %r14
        xorl    %r15d, %r15d
        subq    %rax, %r15
        sbbq    %rbx, %rax
        sbbq    %rcx, %rbx
        sbbq    %rdx, %rcx
        sbbq    %rbp, %rdx
        sbbq    %rsi, %rbp
        sbbq    %r14, %rsi
        sbbq    $0x0, %r14
        addq    (%rsp), %r15
        adcq    0x8(%rsp), %rax
        adcq    0x10(%rsp), %rbx
        adcq    0x18(%rsp), %rcx
        adcq    0x20(%rsp), %rdx
        adcq    0x28(%rsp), %rbp
        adcq    $0x1, %rsi
        adcq    $0x0, %r14
        addq    %r8, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %rbp
        adcq    $0x0, %rsi
        adcq    $0x0, %r14
        addq    %r8, %rbx
        adcq    %r9, %rcx
        adcq    %r10, %rdx
        adcq    %r11, %rbp
        adcq    %r12, %rsi
        adcq    %r13, %r14
        movl    $0x0, %r8d
        adcq    %r8, %r8
        movq    %rsi, %r9
        shlq    $0x20, %r9
        movq    %r14, %r10
        shldq   $0x20, %rsi, %r10
        movq    %r8, %r11
        shldq   $0x20, %r14, %r11
        xorl    %r12d, %r12d
        subq    %r9, %r12
        sbbq    %r10, %r9
        sbbq    %r11, %r10
        sbbq    $0x0, %r11
        addq    %rsi, %r12
        adcq    %r14, %r9
        adcq    %r8, %r10
        adcq    $0x0, %r11
        addq    %rsi, %r10
        adcq    %r14, %r11
        adcq    $0x0, %r8
        addq    %r12, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r8, %rdx
        adcq    $0x0, %rbp
        movl    $0x0, %r13d
        adcq    $0xffffffffffffffff, %r13
        movabsq $0xffffffff00000001, %r9
        andq    %r13, %r9
        movl    %r13d, %r10d
        movq    %r13, %r11
        negq    %r11
        subq    %r9, %r15
        sbbq    %r10, %rax
        sbbq    %r11, %rbx
        sbbq    $0x0, %rcx
        sbbq    $0x0, %rdx
        sbbq    $0x0, %rbp
        movq    %r15, (%rdi)
        movq    %rax, 0x8(%rdi)
        movq    %rbx, 0x10(%rdi)
        movq    %rcx, 0x18(%rdi)
        movq    %rdx, 0x20(%rdi)
        movq    %rbp, 0x28(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)
        movq    (%rsi), %rax
        mulq    %rax
        movq    %rax, (%rsp)
        movq    %rdx, %rbx
        xorl    %ebp, %ebp
        xorl    %r14d, %r14d
        movq    (%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r14
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0x0, %r14
        movq    %rbx, 0x8(%rsp)
        xorl    %ebx, %ebx
        movq    0x8(%rsi), %rax
        mulq    %rax
        addq    %rax, %rbp
        adcq    %rdx, %r14
        adcq    $0x0, %rbx
        movq    (%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %rbx
        addq    %rax, %rbp
        adcq    %rdx, %r14
        adcq    $0x0, %rbx
        movq    %rbp, 0x10(%rsp)
        movq    (%rsi), %rax
        mulq     0x18(%rsi)
        xorl    %ebp, %ebp
        movq    %rax, %rcx
        movq    %rdx, %r15
        movq    0x8(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rax, %rcx
        adcq    %rdx, %r15
        adcq    $0x0, %rbp
        addq    %rcx, %rcx
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        addq    %rcx, %r14
        adcq    %r15, %rbx
        adcq    $0x0, %rbp
        movq    %r14, 0x18(%rsp)
        movq    (%rsi), %rax
        mulq     0x20(%rsi)
        xorl    %r8d, %r8d
        movq    %rax, %rcx
        movq    %rdx, %r15
        movq    0x8(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rax, %rcx
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        addq    %rcx, %rcx
        adcq    %r15, %r15
        adcq    %r8, %r8
        addq    %rcx, %rbx
        adcq    %r15, %rbp
        adcq    $0x0, %r8
        movq    0x10(%rsi), %rax
        mulq    %rax
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0x0, %r8
        movq    %rbx, 0x20(%rsp)
        movq    (%rsi), %rax
        mulq     0x28(%rsi)
        xorl    %r9d, %r9d
        movq    %rax, %rcx
        movq    %rdx, %r15
        movq    0x8(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %rcx
        adcq    %rdx, %r15
        adcq    $0x0, %r9
        movq    0x10(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rax, %rcx
        adcq    %rdx, %r15
        adcq    $0x0, %r9
        addq    %rcx, %rcx
        adcq    %r15, %r15
        adcq    %r9, %r9
        addq    %rcx, %rbp
        adcq    %r15, %r8
        adcq    $0x0, %r9
        movq    %rbp, 0x28(%rsp)
        movq    0x8(%rsi), %rax
        mulq     0x28(%rsi)
        xorl    %r10d, %r10d
        movq    %rax, %rcx
        movq    %rdx, %r15
        movq    0x10(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %rcx
        adcq    %rdx, %r15
        adcq    $0x0, %r10
        addq    %rcx, %rcx
        adcq    %r15, %r15
        adcq    %r10, %r10
        addq    %rcx, %r8
        adcq    %r15, %r9
        adcq    $0x0, %r10
        movq    0x18(%rsi), %rax
        mulq    %rax
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0x10(%rsi), %rax
        mulq     0x28(%rsi)
        xorl    %r11d, %r11d
        movq    %rax, %rcx
        movq    %rdx, %r15
        movq    0x18(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %rcx
        adcq    %rdx, %r15
        adcq    $0x0, %r11
        addq    %rcx, %rcx
        adcq    %r15, %r15
        adcq    %r11, %r11
        addq    %rcx, %r9
        adcq    %r15, %r10
        adcq    $0x0, %r11
        xorl    %r12d, %r12d
        movq    0x18(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r12
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x20(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorl    %r13d, %r13d
        movq    0x20(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r13
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x28(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r9, %rbx
        shldq   $0x20, %r8, %rbx
        movq    %r10, %rcx
        shldq   $0x20, %r9, %rcx
        movq    %r11, %rdx
        shldq   $0x20, %r10, %rdx
        movq    %r12, %rbp
        shldq   $0x20, %r11, %rbp
        movq    %r13, %rsi
        shldq   $0x20, %r12, %rsi
        movq    %r13, %r14
        shrq    $0x20, %r14
        xorl    %r15d, %r15d
        subq    %rax, %r15
        sbbq    %rbx, %rax
        sbbq    %rcx, %rbx
        sbbq    %rdx, %rcx
        sbbq    %rbp, %rdx
        sbbq    %rsi, %rbp
        sbbq    %r14, %rsi
        sbbq    $0x0, %r14
        addq    (%rsp), %r15
        adcq    0x8(%rsp), %rax
        adcq    0x10(%rsp), %rbx
        adcq    0x18(%rsp), %rcx
        adcq    0x20(%rsp), %rdx
        adcq    0x28(%rsp), %rbp
        adcq    $0x1, %rsi
        adcq    $0x0, %r14
        addq    %r8, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %rbp
        adcq    $0x0, %rsi
        adcq    $0x0, %r14
        addq    %r8, %rbx
        adcq    %r9, %rcx
        adcq    %r10, %rdx
        adcq    %r11, %rbp
        adcq    %r12, %rsi
        adcq    %r13, %r14
        movl    $0x0, %r8d
        adcq    %r8, %r8
        movq    %rsi, %r9
        shlq    $0x20, %r9
        movq    %r14, %r10
        shldq   $0x20, %rsi, %r10
        movq    %r8, %r11
        shldq   $0x20, %r14, %r11
        xorl    %r12d, %r12d
        subq    %r9, %r12
        sbbq    %r10, %r9
        sbbq    %r11, %r10
        sbbq    $0x0, %r11
        addq    %rsi, %r12
        adcq    %r14, %r9
        adcq    %r8, %r10
        adcq    $0x0, %r11
        addq    %rsi, %r10
        adcq    %r14, %r11
        adcq    $0x0, %r8
        addq    %r12, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r8, %rdx
        adcq    $0x0, %rbp
        movl    $0x0, %r13d
        adcq    $0xffffffffffffffff, %r13
        movabsq $0xffffffff00000001, %r9
        andq    %r13, %r9
        movl    %r13d, %r10d
        movq    %r13, %r11
        negq    %r11
        subq    %r9, %r15
        sbbq    %r10, %rax
        sbbq    %r11, %rbx
        sbbq    $0x0, %rcx
        sbbq    $0x0, %rdx
        sbbq    $0x0, %rbp
        movq    %r15, (%rdi)
        movq    %rax, 0x8(%rdi)
        movq    %rbx, 0x10(%rdi)
        movq    %rcx, 0x18(%rdi)
        movq    %rdx, 0x20(%rdi)
        movq    %rbp, 0x28(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y, both in plain form (6 little-endian
// words each), 3072 bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt_table), 3072
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

        .balign 16
S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt_table):

// 1 * G

        .quad   0x3a545e3872760ab7, 0x5502f25dbf55296c
        .quad   0x59f741e082542a38, 0x6e1d3b628ba79b98
        .quad   0x8eb1c71ef320ad74, 0xaa87ca22be8b0537
        .quad   0x7a431d7c90ea0e5f, 0x0a60b1ce1d7e819d
        .quad   0xe9da3113b5f0b8c0, 0xf8f41dbd289a147c
        .quad   0x5d9e98bf9292dc29, 0x3617de4a96262c6f

// 3 * G

        .quad   0x02d7e5c70500c831, 0xb408bbae5026580d
        .quad   0xbea4f240d3566da6, 0xcb9d3910202dcd06
        .quad   0x64793c7e5fdc7d98, 0x077a41d4606ffa14
        .quad   0xb65f28600a2f1df1, 0xc24abd6be4b5d298
        .quad   0xf7684c0edc111eac, 0x8520b41c85115aa5
        .quad   0x7d0bbe9602a9fc99, 0xc995f7ca0b0c4283

// 5 * G

        .quad   0x0abcdbc3836d84bc, 0x37882f4a1ca297e6
        .quad   0x4f6661cbe56583b0, 0xf208e51dbff98fc5
        .quad   0x573cac5ea025e467, 0x11de24a2c251c777
        .quad   0x184414abe6c1713a, 0x3177686d0ae8fb33
        .quad   0x8c986533b6901aeb, 0x284b447754d5dee8
        .quad   0x0f5837e90a00e7c5, 0x8fa696c77440f92d

// 7 * G

        .quad   0x040f05b48fb6d0e1, 0x8b05526f55b9ebb2
        .quad   0x2d58cc9dfa7b1c50, 0xad6fe997fbea5ffa
        .quad   0xf29f8ebf234edffe, 0x283c1d7365ce4788
        .quad   0x64664cdac512ef8c, 0x30d84ede32a78f9e
        .quad   0xd9c92cd01dbd2256, 0x1a61d867ed799729
        .quad   0xba52efdb8c169047, 0x9475c99061e41b88

// 9 * G

        .quad   0x5c55e4461079118b, 0xc388528bfee2b953
        .quad   0xc6cb1ee285fb6e21, 0x2216f7291e6fd3ba
        .quad   0xf1bf29b8b025b78f, 0x8f0a39a4049bcb3e
        .quad   0x262da4f9ac664af8, 0x9e743efedfd51b68
        .quad   0xb7678854aed9b302, 0x9a9b3d7ca3c400c6
        .quad   0x452c4a5322c3a979, 0x62c77e1438b601d6

// 11 * G

        .quad   0x26356f3b55b4ddd8, 0x4749b66e3afb81d6
        .quad   0x56c9fd14892d3f8c, 0x7fe935ed5837c374
        .quad   0xda1eeec2904816c5, 0x099056e27da7b998
        .quad   0x7d5dba8138c5e0bb, 0x5466d51263aaff35
        .quad   0x43ff93f41b52a325, 0x6fc4eed8dfc363fd
        .quad   0x688505544ac5e039, 0x2e4c0c234e30ab96

// 13 * G

        .quad   0xaaf1ca1e3b5cbce7, 0x9ee5f441abd99f1b
        .quad   0x6267bcd1f0f11c13, 0x9632bff9f01f873f
        .quad   0xafdaf5002ffcc6ab, 0xa567ba97b67aea5b
        .quad   0x6423a12736f429cc, 0x776bcb8272218a7d
        .quad   0x86329be057857d66, 0x5185595046932ec0
        .quad   0x644e4147af164ecc, 0xde1b38b3989f3318

// 15 * G

        .quad   0x4b88701a9606860b, 0xa849557a10b6383b
        .quad   0x5b21f9f7da7c4e9c, 0x22a94156fff01c20
        .quad   0x8cc15c11d8135255, 0xb3d13fc8b32b0105
        .quad   0x985d588d33f7bd62, 0x838d24f8b284af50
        .quad   0x84d1114373dfbfd9, 0xeebac4a11d749af4
        .quad   0x1b049b2536164b1b, 0x152919e7df9162a6

// 17 * G

        .quad   0xcaf3a9add9ffcc03, 0x17012a991af1f486
        .quad   0xdcc614e42e5805f8, 0x692befb0733b41e6
        .quad   0x00a5ebbcb13e1a32, 0x4099952208b48896
        .quad   0xfa650ef5e23b09a0, 0x04da4d2faa9680ec
        .quad   0x9b797d277f2388b3, 0x163ad3f8008ad0cd
        .quad   0x39474594af603598, 0x5ecf947778330598

// 19 * G

        .quad   0x9599e68713f5d41b, 0x59c8651060801c0e
        .quad   0x12390b430467aabf, 0xe07dbecca86cd9b0
        .quad   0x16858a211d750b77, 0x8d481dab912bc8ab
        .quad   0x6995b07e75e52245, 0x11ffba5608004e64
        .quad   0x594b32fd7adc0e8c, 0xb2291b68a1039aa0
        .quad   0x7be99f2a60669050, 0xa1592ff012146085

// 21 * G

        .quad   0x626b4c175eb77422, 0x46a37313df88fd64
        .quad   0xf9936136bf42cdb7, 0x606290985f8283f5
        .quad   0xc7817121057d46e1, 0x27935df4e25c6f47
        .quad   0x9d5606eb10c69f84, 0x2b6f8d9838ef0c13
        .quad   0x585d9c4e6c615b53, 0xa4f2d4aec079c6b7
        .quad   0x9ab1a3798d1e3524, 0x380a1a3b4898d4cd

// 23 * G

        .quad   0x1e555ebc684aac81, 0x84a900a91f7c4ab5
        .quad   0xa68749c30c7f9aa4, 0x22c0102fd4293a78
        .quad   0xe741a4a8000d5eb8, 0x3cb647a5df014c23
        .quad   0x79b65fea0d5a2b14, 0x09be21f6414b9be2
        .quad   0x7afbf0557ead6368, 0x6103c7b0218bc837
        .quad   0x4966f85ebdc18cb4, 0x28300479a8f88dd0

// 25 * G

        .quad   0x46f41be83716be9a, 0x31a8a58b3dcb2ca4
        .quad   0x555746bd28fda974, 0x07c4d76fab5ce0a3
        .quad   0x9ee9eb5267946762, 0xe4c6d5cb9183a670
        .quad   0xffaf54d7e6aac897, 0x09a957bbac49722c
        .quad   0x6280b8afe5d6a5a2, 0x5942e18d15922f20
        .quad   0xc0027f165dd74ca9, 0xa37245523aa57845

// 27 * G

        .quad   0x6b4eedfa23e2e546, 0x20761bc15898e1b0
        .quad   0x4acb49c0d7ba04e2, 0x08e3acaa2b4a8d3a
        .quad   0x3c316d5a82c8b705, 0x9c5fa2c13f418e62
        .quad   0x529fb56479f48752, 0x0ef2c4b2213f519b
        .quad   0x6f015651bd9218e3, 0x94fdf1b7da9e5955
        .quad   0x5afe81503cb7bf61, 0xf641de0cb075851a

// 29 * G

        .quad   0x977bb83b1eb1a373, 0xad69e407f57b1e27
        .quad   0xfa46d04f4d4dfca2, 0x6e0af4f41cbcde50
        .quad   0xd7b75810ce554ee5, 0xf1bc35f9656c6eea
        .quad   0x53e0d05ef28faf29, 0x3ffe8f5147848a0e
        .quad   0x531f70960a30e838, 0x8d7aec776d94fc70
        .quad   0xf733c547c0f2b3dc, 0x2458497a559bcdcc

// 31 * G

        .quad   0x0c8361dba9eb28b9, 0x061fa485bd1b8a65
        .quad   0x9d3993124d374e62, 0xc73e3336394c98c5
        .quad   0x04fcfa12c087d446, 0xf2e6f06f0ea533e8
        .quad   0x3152f5ba7852680c, 0x3e8802c6d2fc9ebf
        .quad   0x3fb0b9ac114251cd, 0x4a041a8651780d31
        .quad   0xf9e442612fcffbd1, 0x8f86e464c200bc46

// 33 * G

        .quad   0xaefd7fec482c802a, 0x631eaed97add3fe2
        .quad   0xaf246b3f70bec90d, 0x55492715879f54bd
        .quad   0xa92758f2773bb6c9, 0x38dbd58238c21bbc
        .quad   0x599a066726d333bb, 0xd3145ea7abbf4370
        .quad   0x7b86f2aba9bd9527, 0xeff54a716511f5f1
        .quad   0x12a77e148373d30f, 0x828c26694df81889

// 35 * G

        .quad   0x29e4ae10ae1410ea, 0xc998b7fd7b3813ca
        .quad   0x55a0270e5859145d, 0xc3675bf4f728f3ac
        .quad   0x9b9863d46535a5ab, 0x77c12dceca498ff9
        .quad   0x35747e089cbeef77, 0xc20c5f0bbef22673
        .quad   0x00487a48cee2b22c, 0x396e7fb8964f4304
        .quad   0xd302f0d0bd10269e, 0xeee351bc34276d3a

// 37 * G

        .quad   0x2a07272d05de389d, 0xe56ba2d9cafcb448
        .quad   0x41c36c0122a10654, 0xd850ac1e45c8fcb9
        .quad   0xfdb4300af2deaadc, 0x1221b1e1be96dfe8
        .quad   0x533ffb21939dd273, 0x5f4f2a9231bf6723
        .quad   0xb233124188d17ebb, 0x059953dd8965d97d
        .quad   0x1ad8460e2e216618, 0x50b225fa8a5ed838

// 39 * G

        .quad   0x15ac797ea8f8fedb, 0x4983e9bc8a47b24d
        .quad   0x35b72c15f264347c, 0x31c65d0bd2d3642c
        .quad   0x8224c2dcc11702de, 0x9bc6b65436262167
        .quad   0xc0979304abbcfcd4, 0x6ad799aed585d888
        .quad   0x22e5893043a248bf, 0xdba18218185770c7
        .quad   0x7147eed091efb368, 0x4482f093849864ec

// 41 * G

        .quad   0x10f3f39e87c76293, 0x077b05ca6a94f76d
        .quad   0x10d10234b609b8c7, 0x5185d456b279a184
        .quad   0x411a5ed920a88b09, 0x2ce37b2917ad0d5c
        .quad   0xcf8a7d7be2a7607e, 0x4dda48b4fa5d1dfd
        .quad   0x8208f6db859227bb, 0xbab5b7b88f803547
        .quad   0xdabde6f484adc04f, 0xbf27e3e07ba0ebb9

// 43 * G

        .quad   0x80dddc249a26a33d, 0xaa49a4148fbebc67
        .quad   0xaba8ddfa4745a605, 0x4de52ef9689a5eb5
        .quad   0xa5a2ff485cf5a64f, 0x9c3adb9111fe252c
        .quad   0x344000dc47355061, 0xdbae5b8175af7420
        .quad   0x4c69c4c0108a6a32, 0x69dcb8452f057663
        .quad   0x50b9f80b22b4829a, 0x83e8d95f813af4db

// 45 * G

        .quad   0xa5b68a56bbfef50f, 0xb03d491de84ea016
        .quad   0x258449c2e28cd17c, 0xadd9c644fd8393e3
        .quad   0x3bce43bec4f4609e, 0x6ce3bf11431d1d9c
        .quad   0x36dde9917c570471, 0x8105da32421e5cfe
        .quad   0x58d74fe2bc8777e0, 0x918800e37b4e4aa8
        .quad   0x7c76075539542abd, 0xc3325e274b23604e

// 47 * G

        .quad   0xd5254db0689a30fe, 0x21e9e8ccc22e6b2c
        .quad   0xe2a9530742a384f1, 0xc870bf64c76762c0
        .quad   0xa06f4ca5fa30e0bc, 0x1273f595eaba5df1
        .quad   0xcbdaf9963d58f4ce, 0xa7147a032edfc8b0
        .quad   0x13cce2421581486c, 0xa1afe32ae0ca83c2
        .quad   0xa0db552ca682b49f, 0x62737fc8fe0818cb

// 49 * G

        .quad   0x9da43e8e5a0e8cf2, 0x8828f5b191d03d1c
        .quad   0xdd74d976a4911734, 0x7486cc53003ed182
        .quad   0xf504f32fc1211afd, 0xa6c36459d1243ff7
        .quad   0x2e6ddb768c63b40a, 0x38a1bc0bc57b89f6
        .quad   0x22899f57821ad25b, 0x0bd72553fa3365b4
        .quad   0x1cebd105c28a71d0, 0x58279fcdf96c71d9

// 51 * G

        .quad   0xffe06fbae0068fb0, 0xa618a8cc08d1b992
        .quad   0x7126ed3b510b0341, 0x0b4a2a1247e8f2cc
        .quad   0xa86d2c9e23c2f5bc, 0x8bc6057da46fdafb
        .quad   0x6cb597b8e22c2ce9, 0x54c6d084dd6077f5
        .quad   0x42fed20299ce9705, 0x777fe7595994ae0d
        .quad   0xfbf2a22fd1f1985d, 0xfea19f27f6881a60

// 53 * G

        .quad   0x90903c9d776e9fa3, 0xff2ca2a90bdc08ac
        .quad   0x8f41cbe07c3e20b6, 0x88e935bdd5f169ba
        .quad   0x92288353932cf408, 0xa0e5cd10144167c5
        .quad   0xfc5c555ade9e587e, 0x0c9dcbea9d4197aa
        .quad   0xe7dbf0ae17f7fd0a, 0xd6396c943a16024e
        .quad   0xaa542f5c1e7ce4be, 0x120de79718d154fe

// 55 * G

        .quad   0x3bb25771ff2b4f85, 0x30d0a0e2e2ee7c87
        .quad   0xf22f519eeae1eb01, 0xf36d925a4f0112f5
        .quad   0x307d064e7750ab08, 0xa059cd75571b3507
        .quad   0xaec87aa569c8d6cc, 0xa880c76b8849bcd5
        .quad   0x0fa0147d878235aa, 0xfc311351556408ff
        .quad   0x026d8cebfcdfc32e, 0x40f6ae62c5a75f70

// 57 * G

        .quad   0x709d6a38b6ecb8bd, 0x07fd3823a2b10416
        .quad   0x78baa65996532279, 0x6c3eb8b272461fc7
        .quad   0x4f1cec9879cabece, 0x8654ddc7eb10d5a8
        .quad   0xb867bea8e3578549, 0x88d6dbd5abb99b51
        .quad   0x7d1d13d1aa1c7e40, 0x742599e648fd7ea4
        .quad   0x830567af763ec9d0, 0x3127066c11092e88

// 59 * G

        .quad   0xba77d70f99fe20b0, 0xbbf7b15b29f59772
        .quad   0xa2b93e41e5a75d8a, 0x91e7691569202b98
        .quad   0x4296f482176d1b01, 0xcc42cb6ad9f7161a
        .quad   0xda74d5345e24d63f, 0x182916746338781d
        .quad   0xc23168cdfb54deb9, 0xea4223f449e3895e
        .quad   0x91646e65069fa685, 0xbbd6bb6bad8516d3

// 61 * G

        .quad   0x5c24cc10bda2cc75, 0xb5e5a6d1fb4071db
        .quad   0xa92542dbf5872edc, 0x5f729644b4fa011f
        .quad   0x870b7900c1c47689, 0x0a12151e620a81a2
        .quad   0xa13e157ec5a3e83c, 0x84fb986767fb8c48
        .quad   0xcf6593451a9a0698, 0x4479d4c75bb1d9f1
        .quad   0xe15002475bc0a80c, 0x857c802960eaebb7

// 63 * G

        .quad   0xafd574f7e008f8af, 0x941560583def5431
        .quad   0x3c968cfbb83c8f7b, 0xac334769de358b33
        .quad   0x2cae508f5164ca6c, 0xb32e89eb942aab11
        .quad   0xc81abe0944e11e2c, 0x35daedff59e74a1a
        .quad   0x79cddd7a04990095, 0xa770fc48b73edc06
        .quad   0x24e2bf69603ffd5b, 0xb1e3ae7166d97103
