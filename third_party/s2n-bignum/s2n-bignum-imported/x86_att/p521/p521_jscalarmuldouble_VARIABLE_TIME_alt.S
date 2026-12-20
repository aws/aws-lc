// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-521, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[9], point[27], bscalar[9]; output res[27]
//
// extern void p521_jscalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 27],
//    const uint64_t scalar[static 9],
//    const uint64_t point[static 27],
//    const uint64_t bscalar[static 9]);
//
// Input and output points are assumed to be in Jacobian form, as for
// p521_jscalarmul_alt: each point argument is a triple (x,y,z) representing
// the affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. The coordinates of the input point are
// assumed to be fully reduced modulo p_521.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-521, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 576-bit numbers
// (they are reduced modulo n_521 first). If the result is the point at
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



        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        .text
        .balign 32

// Size of individual field elements and points

#define NUMSIZE 72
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
#define TMP 216
#define TABENT 432
#define ZZ2 576
#define ZZ3 648

#define ACC_C (8+ACC)
#define TMP_C (8+TMP)
#define TABENT_C (8+TABENT)
#define ZZ2_C (8+ZZ2)
#define ZZ3_C (8+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define JTAB 720
#define ATAB 2448
#define PRODZ 3600
#define INVP 4104
#define INVZ 4176
#define INVZ2 4248
#define INVZ3 4320

// The scalars reduced modulo n_521 and their wNAF digits (one signed byte
// per digit, 522 digits each)

#define SCALARQ 4392
#define SCALARG 4464
#define DIGQ 4536
#define DIGG 5058

#define NSPACE 5584

S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt):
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_standard)
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_standard:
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

// Preserve the "res" input argument, keep the "point" and "bscalar" ones
// in %r13 and %r14 for now, and point at the table of G multiples

        movq    %rdi, res
        movq    %rdx, %r13
        movq    %rcx, %r14
        leaq    S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)(%rip), gtab

// Reduce the scalars modulo n_521, writing them to "scalarq" and "scalarg"

        leaq    SCALARQ(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

        leaq    SCALARG(%rsp), %rdi
        movq    %r14, %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_521.
// In the following, ZF is set iff the point is at infinity, and then %rax
// is zero.

        movq    144(%r13), %rax
        orq     152(%r13), %rax
        orq     160(%r13), %rax
        orq     168(%r13), %rax
        orq     176(%r13), %rax
        orq     184(%r13), %rax
        orq     192(%r13), %rax
        orq     200(%r13), %rax
        orq     208(%r13), %rax

// Replace the reduced scalar by 0 in that case

        movq    SCALARQ(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ(%rsp)
        movq    SCALARQ+8(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+8(%rsp)
        movq    SCALARQ+16(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+16(%rsp)
        movq    SCALARQ+24(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+24(%rsp)
        movq    SCALARQ+32(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+32(%rsp)
        movq    SCALARQ+40(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+40(%rsp)
        movq    SCALARQ+48(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+48(%rsp)
        movq    SCALARQ+56(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+56(%rsp)
        movq    SCALARQ+64(%rsp), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+64(%rsp)

// Set the first Jacobian table entry to the point, or to G with z = 1

        movq    (%r13), %r8
        cmovzq  (gtab), %r8
        movq    %r8, JTAB(%rsp)
        movq    8(%r13), %r8
        cmovzq  8(gtab), %r8
        movq    %r8, JTAB+8(%rsp)
        movq    16(%r13), %r8
        cmovzq  16(gtab), %r8
        movq    %r8, JTAB+16(%rsp)
        movq    24(%r13), %r8
        cmovzq  24(gtab), %r8
        movq    %r8, JTAB+24(%rsp)
        movq    32(%r13), %r8
        cmovzq  32(gtab), %r8
        movq    %r8, JTAB+32(%rsp)
        movq    40(%r13), %r8
        cmovzq  40(gtab), %r8
        movq    %r8, JTAB+40(%rsp)
        movq    48(%r13), %r8
        cmovzq  48(gtab), %r8
        movq    %r8, JTAB+48(%rsp)
        movq    56(%r13), %r8
        cmovzq  56(gtab), %r8
        movq    %r8, JTAB+56(%rsp)
        movq    64(%r13), %r8
        cmovzq  64(gtab), %r8
        movq    %r8, JTAB+64(%rsp)
        movq    72(%r13), %r8
        cmovzq  72(gtab), %r8
        movq    %r8, JTAB+72(%rsp)
        movq    80(%r13), %r8
        cmovzq  80(gtab), %r8
        movq    %r8, JTAB+80(%rsp)
        movq    88(%r13), %r8
        cmovzq  88(gtab), %r8
        movq    %r8, JTAB+88(%rsp)
        movq    96(%r13), %r8
        cmovzq  96(gtab), %r8
        movq    %r8, JTAB+96(%rsp)
        movq    104(%r13), %r8
        cmovzq  104(gtab), %r8
        movq    %r8, JTAB+104(%rsp)
        movq    112(%r13), %r8
        cmovzq  112(gtab), %r8
        movq    %r8, JTAB+112(%rsp)
        movq    120(%r13), %r8
        cmovzq  120(gtab), %r8
        movq    %r8, JTAB+120(%rsp)
        movq    128(%r13), %r8
        cmovzq  128(gtab), %r8
        movq    %r8, JTAB+128(%rsp)
        movq    136(%r13), %r8
        cmovzq  136(gtab), %r8
        movq    %r8, JTAB+136(%rsp)
        movq    144(%r13), %r8
        movq    $0x0000000000000001, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+144(%rsp)
        movq    152(%r13), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+152(%rsp)
        movq    160(%r13), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+160(%rsp)
        movq    168(%r13), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+168(%rsp)
        movq    176(%r13), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+176(%rsp)
        movq    184(%r13), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+184(%rsp)
        movq    192(%r13), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+192(%rsp)
        movq    200(%r13), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+200(%rsp)
        movq    208(%r13), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+208(%rsp)

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        leaq    DIGQ(%rsp), %rdi
        leaq    SCALARQ(%rsp), %rsi
        movl    $5, %edx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

        leaq    DIGG(%rsp), %rdi
        leaq    SCALARG(%rsp), %rsi
        movl    $7, %edx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_521, none of these additions is exceptional.

        leaq    TMP(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)

        leaq    JTAB+JACSIZE*1(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        leaq    JTAB+JACSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        leaq    JTAB+JACSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        leaq    JTAB+JACSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        leaq    JTAB+JACSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        leaq    JTAB+JACSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        leaq    JTAB+JACSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (modular multiplications).

        leaq    PRODZ(%rsp), %rdi
        leaq    JTAB+2*NUMSIZE(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 7

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 6

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 5

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 4

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 3

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 2

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 1

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*1(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+AFFSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 0

        leaq    INVZ2(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ATAB+NUMSIZE(%rsp), %rdi
        leaq    JTAB+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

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
        movq    %rax, ACC+144(%rsp)
        movq    %rax, ACC+152(%rsp)
        movq    %rax, ACC+160(%rsp)
        movq    %rax, ACC+168(%rsp)
        movq    %rax, ACC+176(%rsp)
        movq    %rax, ACC+184(%rsp)
        movq    %rax, ACC+192(%rsp)
        movq    %rax, ACC+200(%rsp)
        movq    %rax, ACC+208(%rsp)

// Main loop over the digit positions from the top, j = 521, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        leaq    DIGQ(%rsp), digq
        leaq    DIGG(%rsp), digg
        movl    $521, %ebp

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)

        movzbl (digq,j), %esi
        testl   %esi, %esi
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipq
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        leaq    ATAB(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzbl (digg,j), %esi
        testl   %esi, %esi
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipg
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    gtab, %rdi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipg:

        subq    $1, j
        jnc     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mainloop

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
        movq    ACC+144(%rsp), %rax
        movq    %rax, 144(res)
        movq    ACC+152(%rsp), %rax
        movq    %rax, 152(res)
        movq    ACC+160(%rsp), %rax
        movq    %rax, 160(res)
        movq    ACC+168(%rsp), %rax
        movq    %rax, 168(res)
        movq    ACC+176(%rsp), %rax
        movq    %rax, 176(res)
        movq    ACC+184(%rsp), %rax
        movq    %rax, 184(res)
        movq    ACC+192(%rsp), %rax
        movq    %rax, 192(res)
        movq    ACC+200(%rsp), %rax
        movq    %rax, 200(res)
        movq    ACC+208(%rsp), %rax
        movq    %rax, 208(res)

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
S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
#endif

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^521. RDI points at the
// output, 522 signed bytes d_0, ..., d_521; RSI at k as 9 words; RDX is
// the width w (2 <= w <= 8). The digits are each zero or odd with
// |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of the
// remaining number (between 0 and 2^w) is kept: if it is odd the digit is
// its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise the
// digit is 0; then it is halved and the next bit of k added at the top.
// Registers: %r8 = w, %r9 = 0, %r10 = 2^(w-1), %r11 = i, %rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode:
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
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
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
        cmpq    $522, %r11
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// RDI points at an affine table whose entry i (at RDI + 144 * i) is
// (2 * i + 1) times some point, RSI is a nonzero odd digit d, and T is the
// entry (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in
// variable time): the mixed addition gives z = 0 exactly when acc = T or
// acc = -T, and those two cases are distinguished by comparing the y
// coordinates. Only %rax, %rcx, %rdx, %rsi and %rdi are modified here; the local
// subroutines called preserve %rbx, %rbp and %r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START

// Point at the table entry, RDI + 144 * (|d| >> 1)

        movq    %rsi, %rax
        negq    %rax
        cmovs   %rsi, %rax
        shrq    $1, %rax
        leaq    (%rax,%rax,8), %rax
        shlq    $4, %rax
        addq    %rax, %rdi

// Copy it to "tabent", with y replaced by p_521 - y if d < 0. Since y is
// at most p_521 = 2^521 - 1, p_521 - y is y with its 521 bits complemented,
// i.e. NOT applied to the low 8 words and XOR 0x1FF to the top one. The
// top word is done first since the XOR changes the flags.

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
        movq    48(%rdi), %rax
        movq    %rax, TABENT_C+48(%rsp)
        movq    56(%rdi), %rax
        movq    %rax, TABENT_C+56(%rsp)
        movq    64(%rdi), %rax
        movq    %rax, TABENT_C+64(%rsp)
        movq    136(%rdi), %rax
        movq    %rax, %rcx
        xorq    $0x1ff, %rcx
        testq   %rsi, %rsi
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+136(%rsp)
        movq    72(%rdi), %rax
        movq    %rax, %rcx
        notq    %rcx
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+72(%rsp)
        movq    80(%rdi), %rax
        movq    %rax, %rcx
        notq    %rcx
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+80(%rsp)
        movq    88(%rdi), %rax
        movq    %rax, %rcx
        notq    %rcx
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+88(%rsp)
        movq    96(%rdi), %rax
        movq    %rax, %rcx
        notq    %rcx
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+96(%rsp)
        movq    104(%rdi), %rax
        movq    %rax, %rcx
        notq    %rcx
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+104(%rsp)
        movq    112(%rdi), %rax
        movq    %rax, %rcx
        notq    %rcx
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+112(%rsp)
        movq    120(%rdi), %rax
        movq    %rax, %rcx
        notq    %rcx
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+120(%rsp)
        movq    128(%rdi), %rax
        movq    %rax, %rcx
        notq    %rcx
        cmovs   %rcx, %rax
        movq    %rax, TABENT_C+128(%rsp)

// Mixed addition tmp := acc + tabent

        leaq    TMP_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        leaq    TABENT_C(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        movq    TMP_C+144(%rsp), %rax
        orq     TMP_C+152(%rsp), %rax
        orq     TMP_C+160(%rsp), %rax
        orq     TMP_C+168(%rsp), %rax
        orq     TMP_C+176(%rsp), %rax
        orq     TMP_C+184(%rsp), %rax
        orq     TMP_C+192(%rsp), %rax
        orq     TMP_C+200(%rsp), %rax
        orq     TMP_C+208(%rsp), %rax
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        leaq    ZZ2_C(%rsp), %rdi
        leaq    ACC_C+144(%rsp), %rsi
        leaq    ACC_C+144(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ZZ3_C(%rsp), %rdi
        leaq    ZZ2_C(%rsp), %rsi
        leaq    ACC_C+144(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        leaq    ZZ2_C(%rsp), %rdi
        leaq    TABENT_C+72(%rsp), %rsi
        leaq    ZZ3_C(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        movq    ZZ2_C(%rsp), %rax
        xorq    ACC_C+72(%rsp), %rax
        movq    ZZ2_C+8(%rsp), %rcx
        xorq    ACC_C+80(%rsp), %rcx
        orq     %rcx, %rax
        movq    ZZ2_C+16(%rsp), %rcx
        xorq    ACC_C+88(%rsp), %rcx
        orq     %rcx, %rax
        movq    ZZ2_C+24(%rsp), %rcx
        xorq    ACC_C+96(%rsp), %rcx
        orq     %rcx, %rax
        movq    ZZ2_C+32(%rsp), %rcx
        xorq    ACC_C+104(%rsp), %rcx
        orq     %rcx, %rax
        movq    ZZ2_C+40(%rsp), %rcx
        xorq    ACC_C+112(%rsp), %rcx
        orq     %rcx, %rax
        movq    ZZ2_C+48(%rsp), %rcx
        xorq    ACC_C+120(%rsp), %rcx
        orq     %rcx, %rax
        movq    ZZ2_C+56(%rsp), %rcx
        xorq    ACC_C+128(%rsp), %rcx
        orq     %rcx, %rax
        movq    ZZ2_C+64(%rsp), %rcx
        xorq    ACC_C+136(%rsp), %rcx
        orq     %rcx, %rax
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        leaq    ACC_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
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
        movq    TMP_C+144(%rsp), %rax
        movq    %rax, ACC_C+144(%rsp)
        movq    TMP_C+152(%rsp), %rax
        movq    %rax, ACC_C+152(%rsp)
        movq    TMP_C+160(%rsp), %rax
        movq    %rax, ACC_C+160(%rsp)
        movq    TMP_C+168(%rsp), %rax
        movq    %rax, ACC_C+168(%rsp)
        movq    TMP_C+176(%rsp), %rax
        movq    %rax, ACC_C+176(%rsp)
        movq    TMP_C+184(%rsp), %rax
        movq    %rax, ACC_C+184(%rsp)
        movq    TMP_C+192(%rsp), %rax
        movq    %rax, ACC_C+192(%rsp)
        movq    TMP_C+200(%rsp), %rax
        movq    %rax, ACC_C+200(%rsp)
        movq    TMP_C+208(%rsp), %rax
        movq    %rax, ACC_C+208(%rsp)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

// Local copies of subroutines. The point additions p521_jadd_alt and
// p521_jmixadd_alt are the library code with each field multiplication and
// squaring (also the weak one in p521_jadd_alt, which here is fully reduced)
// done by a call of the local copy of bignum_mul_p521_alt or
// bignum_sqr_p521_alt, followed by a reload of the pointers that the call
// overwrites, which are kept in the area otherwise used as temporary
// storage by those operations; the other subroutines, including the more
// frequent p521_jdouble_alt, are complete clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(672)
        movq    %rdx, %rcx
        movq    %rdi, 0x1f8(%rsp)
        movq    %rsi, 0x200(%rsp)
        movq    %rcx, 0x208(%rsp)
        leaq    (%rsp), %rdi
        leaq    0x90(%rsi), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        movq    0x90(%rsi), %rax
        movq    0x98(%rsi), %rdx
        orq     0xa0(%rsi), %rax
        orq     0xa8(%rsi), %rdx
        orq     0xb0(%rsi), %rax
        orq     0xb8(%rsi), %rdx
        orq     0xc0(%rsi), %rax
        orq     0xc8(%rsi), %rdx
        orq     0xd0(%rsi), %rax
        orq     %rdx, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    %rax, 0x288(%rsp)
        movq    0x90(%rcx), %rax
        movq    0x98(%rcx), %rdx
        orq     0xa0(%rcx), %rax
        orq     0xa8(%rcx), %rdx
        orq     0xb0(%rcx), %rax
        orq     0xb8(%rcx), %rdx
        orq     0xc0(%rcx), %rax
        orq     0xc8(%rcx), %rdx
        orq     0xd0(%rcx), %rax
        orq     %rdx, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    %rax, 0x290(%rsp)
        leaq    0x48(%rsp), %rdi
        leaq    0x90(%rcx), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        stc
        movq    0x90(%rsi), %rax
        adcq    0x90(%rcx), %rax
        movq    0x98(%rsi), %rbx
        adcq    0x98(%rcx), %rbx
        movq    0xa0(%rsi), %r8
        adcq    0xa0(%rcx), %r8
        movq    0xa8(%rsi), %r9
        adcq    0xa8(%rcx), %r9
        movq    0xb0(%rsi), %r10
        adcq    0xb0(%rcx), %r10
        movq    0xb8(%rsi), %r11
        adcq    0xb8(%rcx), %r11
        movq    0xc0(%rsi), %r12
        adcq    0xc0(%rcx), %r12
        movq    0xc8(%rsi), %r13
        adcq    0xc8(%rcx), %r13
        movq    0xd0(%rsi), %r14
        adcq    0xd0(%rcx), %r14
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
        leaq    0x48(%rsi), %rdx
        leaq    0xd8(%rsp), %rdi
        leaq    0x90(%rcx), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    0x48(%rcx), %rdx
        leaq    0x120(%rsp), %rdi
        leaq    0x90(%rsi), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    (%rcx), %rdx
        leaq    0x168(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    (%rsi), %rdx
        leaq    0x1b0(%rsp), %rdi
        leaq    0x48(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        movq    0x90(%rsp), %r8
        movq    (%rsp), %rax
        notq    %rax
        addq    %rax, %r8
        movq    0x98(%rsp), %r9
        movq    0x8(%rsp), %rax
        notq    %rax
        adcq    %rax, %r9
        movq    0xa0(%rsp), %r10
        movq    0x10(%rsp), %rax
        notq    %rax
        adcq    %rax, %r10
        movq    0xa8(%rsp), %r11
        movq    0x18(%rsp), %rax
        notq    %rax
        adcq    %rax, %r11
        movq    0xb0(%rsp), %r12
        movq    0x20(%rsp), %rax
        notq    %rax
        adcq    %rax, %r12
        movq    0xb8(%rsp), %r13
        movq    0x28(%rsp), %rax
        notq    %rax
        adcq    %rax, %r13
        movq    0xc0(%rsp), %r14
        movq    0x30(%rsp), %rax
        notq    %rax
        adcq    %rax, %r14
        movq    0xc8(%rsp), %r15
        movq    0x38(%rsp), %rax
        notq    %rax
        adcq    %rax, %r15
        movq    0xd0(%rsp), %rbx
        movq    0x40(%rsp), %rax
        notq    %rax
        adcq    %rax, %rbx
        movq    0x48(%rsp), %rax
        notq    %rax
        addq    %rax, %r8
        movq    0x50(%rsp), %rax
        notq    %rax
        adcq    %rax, %r9
        movq    0x58(%rsp), %rax
        notq    %rax
        adcq    %rax, %r10
        movq    0x60(%rsp), %rax
        notq    %rax
        adcq    %rax, %r11
        movq    0x68(%rsp), %rax
        notq    %rax
        adcq    %rax, %r12
        movq    0x70(%rsp), %rax
        notq    %rax
        adcq    %rax, %r13
        movq    0x78(%rsp), %rax
        notq    %rax
        adcq    %rax, %r14
        movq    0x80(%rsp), %rax
        notq    %rax
        adcq    %rax, %r15
        movq    0x88(%rsp), %rax
        notq    %rax
        adcq    %rax, %rbx
        leaq    0x400(%rbx), %rbx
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
        leaq    0x1(%rdx), %rbp
        addq    %r8, %rbp
        movl    $0, %ebp
        adcq    %rbp, %rax
        movq    %rbx, %rax
        adcq    %rbp, %rax
        adcq    %rdx, %r8
        adcq    %rbp, %r9
        adcq    %rbp, %r10
        adcq    %rbp, %r11
        adcq    %rbp, %r12
        adcq    %rbp, %r13
        adcq    %rbp, %r14
        adcq    %rbp, %r15
        adcq    %rbp, %rbx
        andq    $0x1FF, %rbx
        movl    $1, %eax
        andq    %r8, %rax
        shlq    $8, %rax
        shrdq   $1, %r9, %r8
        movq    %r8, 0x90(%rsp)
        shrdq   $1, %r10, %r9
        movq    %r9, 0x98(%rsp)
        shrdq   $1, %r11, %r10
        movq    %r10, 0xa0(%rsp)
        shrdq   $1, %r12, %r11
        movq    %r11, 0xa8(%rsp)
        shrdq   $1, %r13, %r12
        movq    %r12, 0xb0(%rsp)
        shrdq   $1, %r14, %r13
        movq    %r13, 0xb8(%rsp)
        shrdq   $1, %r15, %r14
        movq    %r14, 0xc0(%rsp)
        shrdq   $1, %rbx, %r15
        movq    %r15, 0xc8(%rsp)
        shrq    $1, %rbx
        orq     %rax, %rbx
        movq    %rbx, 0xd0(%rsp)
        leaq    0x120(%rsp), %rdx
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    0xd8(%rsp), %rdx
        leaq    0x48(%rsp), %rdi
        leaq    0x48(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        movq    0x168(%rsp), %rax
        subq    0x1b0(%rsp), %rax
        movq    0x170(%rsp), %rdx
        sbbq    0x1b8(%rsp), %rdx
        movq    0x178(%rsp), %r8
        sbbq    0x1c0(%rsp), %r8
        movq    0x180(%rsp), %r9
        sbbq    0x1c8(%rsp), %r9
        movq    0x188(%rsp), %r10
        sbbq    0x1d0(%rsp), %r10
        movq    0x190(%rsp), %r11
        sbbq    0x1d8(%rsp), %r11
        movq    0x198(%rsp), %r12
        sbbq    0x1e0(%rsp), %r12
        movq    0x1a0(%rsp), %r13
        sbbq    0x1e8(%rsp), %r13
        movq    0x1a8(%rsp), %r14
        sbbq    0x1f0(%rsp), %r14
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
        movq    (%rsp), %rax
        subq    0x48(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0x50(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x58(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x60(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x68(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x70(%rsp), %r11
        movq    0x30(%rsp), %r12
        sbbq    0x78(%rsp), %r12
        movq    0x38(%rsp), %r13
        sbbq    0x80(%rsp), %r13
        movq    0x40(%rsp), %r14
        sbbq    0x88(%rsp), %r14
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
        leaq    0x120(%rsp), %rdi
        leaq    0xd8(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    0x240(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    0x1b0(%rsp), %rdx
        leaq    0x1b0(%rsp), %rdi
        leaq    0x120(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    0x168(%rsp), %rdx
        leaq    0x120(%rsp), %rdi
        leaq    0x120(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        movq    0x240(%rsp), %rax
        subq    0x1b0(%rsp), %rax
        movq    0x248(%rsp), %rdx
        sbbq    0x1b8(%rsp), %rdx
        movq    0x250(%rsp), %r8
        sbbq    0x1c0(%rsp), %r8
        movq    0x258(%rsp), %r9
        sbbq    0x1c8(%rsp), %r9
        movq    0x260(%rsp), %r10
        sbbq    0x1d0(%rsp), %r10
        movq    0x268(%rsp), %r11
        sbbq    0x1d8(%rsp), %r11
        movq    0x270(%rsp), %r12
        sbbq    0x1e0(%rsp), %r12
        movq    0x278(%rsp), %r13
        sbbq    0x1e8(%rsp), %r13
        movq    0x280(%rsp), %r14
        sbbq    0x1f0(%rsp), %r14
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
        movq    0x120(%rsp), %rax
        subq    0x1b0(%rsp), %rax
        movq    0x128(%rsp), %rdx
        sbbq    0x1b8(%rsp), %rdx
        movq    0x130(%rsp), %r8
        sbbq    0x1c0(%rsp), %r8
        movq    0x138(%rsp), %r9
        sbbq    0x1c8(%rsp), %r9
        movq    0x140(%rsp), %r10
        sbbq    0x1d0(%rsp), %r10
        movq    0x148(%rsp), %r11
        sbbq    0x1d8(%rsp), %r11
        movq    0x150(%rsp), %r12
        sbbq    0x1e0(%rsp), %r12
        movq    0x158(%rsp), %r13
        sbbq    0x1e8(%rsp), %r13
        movq    0x160(%rsp), %r14
        sbbq    0x1f0(%rsp), %r14
        sbbq    $0x0, %rax
        movq    %rax, 0x240(%rsp)
        sbbq    $0x0, %rdx
        movq    %rdx, 0x248(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x250(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x258(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x260(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x268(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x270(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x278(%rsp)
        sbbq    $0x0, %r14
        andq    $0x1ff, %r14
        movq    %r14, 0x280(%rsp)
        leaq    0x90(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0xd8(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        movq    0x168(%rsp), %rax
        subq    0x120(%rsp), %rax
        movq    0x170(%rsp), %rdx
        sbbq    0x128(%rsp), %rdx
        movq    0x178(%rsp), %r8
        sbbq    0x130(%rsp), %r8
        movq    0x180(%rsp), %r9
        sbbq    0x138(%rsp), %r9
        movq    0x188(%rsp), %r10
        sbbq    0x140(%rsp), %r10
        movq    0x190(%rsp), %r11
        sbbq    0x148(%rsp), %r11
        movq    0x198(%rsp), %r12
        sbbq    0x150(%rsp), %r12
        movq    0x1a0(%rsp), %r13
        sbbq    0x158(%rsp), %r13
        movq    0x1a8(%rsp), %r14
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
        movq    0x1b0(%rsp), %rax
        subq    0xd8(%rsp), %rax
        movq    0x1b8(%rsp), %rdx
        sbbq    0xe0(%rsp), %rdx
        movq    0x1c0(%rsp), %r8
        sbbq    0xe8(%rsp), %r8
        movq    0x1c8(%rsp), %r9
        sbbq    0xf0(%rsp), %r9
        movq    0x1d0(%rsp), %r10
        sbbq    0xf8(%rsp), %r10
        movq    0x1d8(%rsp), %r11
        sbbq    0x100(%rsp), %r11
        movq    0x1e0(%rsp), %r12
        sbbq    0x108(%rsp), %r12
        movq    0x1e8(%rsp), %r13
        sbbq    0x110(%rsp), %r13
        movq    0x1f0(%rsp), %r14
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
        leaq    0x48(%rsp), %rdx
        leaq    0x48(%rsp), %rdi
        leaq    0x240(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        leaq    0x120(%rsp), %rdx
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1f8(%rsp), %rdi
        movq    0x200(%rsp), %rsi
        movq    0x208(%rsp), %rcx
        movq    (%rsp), %rax
        subq    0x48(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0x50(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x58(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x60(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x68(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x70(%rsp), %r11
        movq    0x30(%rsp), %r12
        sbbq    0x78(%rsp), %r12
        movq    0x38(%rsp), %r13
        sbbq    0x80(%rsp), %r13
        movq    0x40(%rsp), %r14
        sbbq    0x88(%rsp), %r14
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
        movq    0x288(%rsp), %rax
        movq    (%rsp), %r8
        movq    0x8(%rsp), %r9
        movq    0x10(%rsp), %r10
        movq    0x18(%rsp), %r11
        movq    0x20(%rsp), %r12
        movq    0x28(%rsp), %r13
        movq    0x30(%rsp), %r14
        movq    0x38(%rsp), %r15
        movq    0x40(%rsp), %rbp
        cmpq    %rax, 0x290(%rsp)
        cmovcq  0x48(%rsi), %r8
        cmovcq  0x50(%rsi), %r9
        cmovcq  0x58(%rsi), %r10
        cmovcq  0x60(%rsi), %r11
        cmovcq  0x68(%rsi), %r12
        cmovcq  0x70(%rsi), %r13
        cmovcq  0x78(%rsi), %r14
        cmovcq  0x80(%rsi), %r15
        cmovcq  0x88(%rsi), %rbp
        cmpq    0x290(%rsp), %rax
        cmovcq  0x48(%rcx), %r8
        cmovcq  0x50(%rcx), %r9
        cmovcq  0x58(%rcx), %r10
        cmovcq  0x60(%rcx), %r11
        cmovcq  0x68(%rcx), %r12
        cmovcq  0x70(%rcx), %r13
        cmovcq  0x78(%rcx), %r14
        cmovcq  0x80(%rcx), %r15
        cmovcq  0x88(%rcx), %rbp
        movq    %r8, (%rsp)
        movq    %r9, 0x8(%rsp)
        movq    %r10, 0x10(%rsp)
        movq    %r11, 0x18(%rsp)
        movq    %r12, 0x20(%rsp)
        movq    %r13, 0x28(%rsp)
        movq    %r14, 0x30(%rsp)
        movq    %r15, 0x38(%rsp)
        movq    %rbp, 0x40(%rsp)
        movq    0x288(%rsp), %rax
        movq    0x90(%rsp), %r8
        movq    0x98(%rsp), %r9
        movq    0xa0(%rsp), %r10
        movq    0xa8(%rsp), %r11
        movq    0xb0(%rsp), %r12
        movq    0xb8(%rsp), %r13
        movq    0xc0(%rsp), %r14
        movq    0xc8(%rsp), %r15
        movq    0xd0(%rsp), %rbp
        cmpq    %rax, 0x290(%rsp)
        cmovcq  0x90(%rsi), %r8
        cmovcq  0x98(%rsi), %r9
        cmovcq  0xa0(%rsi), %r10
        cmovcq  0xa8(%rsi), %r11
        cmovcq  0xb0(%rsi), %r12
        cmovcq  0xb8(%rsi), %r13
        cmovcq  0xc0(%rsi), %r14
        cmovcq  0xc8(%rsi), %r15
        cmovcq  0xd0(%rsi), %rbp
        cmpq    0x290(%rsp), %rax
        cmovcq  0x90(%rcx), %r8
        cmovcq  0x98(%rcx), %r9
        cmovcq  0xa0(%rcx), %r10
        cmovcq  0xa8(%rcx), %r11
        cmovcq  0xb0(%rcx), %r12
        cmovcq  0xb8(%rcx), %r13
        cmovcq  0xc0(%rcx), %r14
        cmovcq  0xc8(%rcx), %r15
        cmovcq  0xd0(%rcx), %rbp
        movq    %r8, 0x90(%rsp)
        movq    %r9, 0x98(%rsp)
        movq    %r10, 0xa0(%rsp)
        movq    %r11, 0xa8(%rsp)
        movq    %r12, 0xb0(%rsp)
        movq    %r13, 0xb8(%rsp)
        movq    %r14, 0xc0(%rsp)
        movq    %r15, 0xc8(%rsp)
        movq    %rbp, 0xd0(%rsp)
        movq    0x288(%rsp), %rax
        movq    0xd8(%rsp), %r8
        movq    0xe0(%rsp), %r9
        movq    0xe8(%rsp), %r10
        movq    0xf0(%rsp), %r11
        movq    0xf8(%rsp), %r12
        movq    0x100(%rsp), %r13
        movq    0x108(%rsp), %r14
        movq    0x110(%rsp), %r15
        movq    0x118(%rsp), %rbp
        cmpq    %rax, 0x290(%rsp)
        cmovcq  (%rsi), %r8
        cmovcq  0x8(%rsi), %r9
        cmovcq  0x10(%rsi), %r10
        cmovcq  0x18(%rsi), %r11
        cmovcq  0x20(%rsi), %r12
        cmovcq  0x28(%rsi), %r13
        cmovcq  0x30(%rsi), %r14
        cmovcq  0x38(%rsi), %r15
        cmovcq  0x40(%rsi), %rbp
        cmpq    0x290(%rsp), %rax
        cmovcq  (%rcx), %r8
        cmovcq  0x8(%rcx), %r9
        cmovcq  0x10(%rcx), %r10
        cmovcq  0x18(%rcx), %r11
        cmovcq  0x20(%rcx), %r12
        cmovcq  0x28(%rcx), %r13
        cmovcq  0x30(%rcx), %r14
        cmovcq  0x38(%rcx), %r15
        cmovcq  0x40(%rcx), %rbp
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)
        movq    %r15, 0x38(%rdi)
        movq    %rbp, 0x40(%rdi)
        movq    (%rsp), %rax
        movq    %rax, 0x48(%rdi)
        movq    0x8(%rsp), %rax
        movq    %rax, 0x50(%rdi)
        movq    0x10(%rsp), %rax
        movq    %rax, 0x58(%rdi)
        movq    0x18(%rsp), %rax
        movq    %rax, 0x60(%rdi)
        movq    0x20(%rsp), %rax
        movq    %rax, 0x68(%rdi)
        movq    0x28(%rsp), %rax
        movq    %rax, 0x70(%rdi)
        movq    0x30(%rsp), %rax
        movq    %rax, 0x78(%rdi)
        movq    0x38(%rsp), %rax
        movq    %rax, 0x80(%rdi)
        movq    0x40(%rsp), %rax
        movq    %rax, 0x88(%rdi)
        movq    0x90(%rsp), %rax
        movq    %rax, 0x90(%rdi)
        movq    0x98(%rsp), %rax
        movq    %rax, 0x98(%rdi)
        movq    0xa0(%rsp), %rax
        movq    %rax, 0xa0(%rdi)
        movq    0xa8(%rsp), %rax
        movq    %rax, 0xa8(%rdi)
        movq    0xb0(%rsp), %rax
        movq    %rax, 0xb0(%rdi)
        movq    0xb8(%rsp), %rax
        movq    %rax, 0xb8(%rdi)
        movq    0xc0(%rsp), %rax
        movq    %rax, 0xc0(%rdi)
        movq    0xc8(%rsp), %rax
        movq    %rax, 0xc8(%rdi)
        movq    0xd0(%rsp), %rax
        movq    %rax, 0xd0(%rdi)
        CFI_INC_RSP(672)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(576)
        movq    0x90(%rsi), %rax
        mulq    %rax
        movq    %rax, 0x1f8(%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0x90(%rsi), %rax
        mulq     0x98(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r11
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    %r9, 0x200(%rsp)
        xorq    %r12, %r12
        movq    0x98(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x90(%rsi), %rax
        mulq     0xa0(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r12
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    %r10, 0x208(%rsp)
        movq    0x90(%rsi), %rax
        mulq     0xa8(%rsi)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsi), %rax
        mulq     0xa0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    %r11, 0x210(%rsp)
        movq    0x90(%rsi), %rax
        mulq     0xb0(%rsi)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsi), %rax
        mulq     0xa8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0xa0(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    %r12, 0x218(%rsp)
        movq    0x90(%rsi), %rax
        mulq     0xb8(%rsi)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsi), %rax
        mulq     0xb0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        movq    0xa0(%rsi), %rax
        mulq     0xa8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0x0, %r15
        movq    %r13, 0x220(%rsp)
        movq    0x90(%rsi), %rax
        mulq     0xc0(%rsi)
        xorq    %r8, %r8
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsi), %rax
        mulq     0xb8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        movq    0xa0(%rsi), %rax
        mulq     0xb0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r8, %r8
        addq    %rbx, %r14
        adcq    %rcx, %r15
        adcq    $0x0, %r8
        movq    0xa8(%rsi), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    %r14, 0x228(%rsp)
        movq    0x90(%rsi), %rax
        mulq     0xc8(%rsi)
        xorq    %r9, %r9
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsi), %rax
        mulq     0xc0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0xa0(%rsi), %rax
        mulq     0xb8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0xa8(%rsi), %rax
        mulq     0xb0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r9, %r9
        addq    %rbx, %r15
        adcq    %rcx, %r8
        adcq    $0x0, %r9
        movq    %r15, 0x230(%rsp)
        movq    0x90(%rsi), %rax
        mulq     0xd0(%rsi)
        xorq    %r10, %r10
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsi), %rax
        mulq     0xc8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0xa0(%rsi), %rax
        mulq     0xc0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0xa8(%rsi), %rax
        mulq     0xb8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r10, %r10
        addq    %rbx, %r8
        adcq    %rcx, %r9
        adcq    $0x0, %r10
        movq    0xb0(%rsi), %rax
        mulq    %rax
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    %r8, 0x238(%rsp)
        movq    0x98(%rsi), %rax
        mulq     0xd0(%rsi)
        xorq    %r11, %r11
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xa0(%rsi), %rax
        mulq     0xc8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0xa8(%rsi), %rax
        mulq     0xc0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0xb0(%rsi), %rax
        mulq     0xb8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r11, %r11
        addq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    $0x0, %r11
        movq    0xa0(%rsi), %rax
        mulq     0xd0(%rsi)
        xorq    %r12, %r12
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xa8(%rsi), %rax
        mulq     0xc8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        movq    0xb0(%rsi), %rax
        mulq     0xc0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r12, %r12
        addq    %rbx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        movq    0xb8(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xa8(%rsi), %rax
        mulq     0xd0(%rsi)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xb0(%rsi), %rax
        mulq     0xc8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        movq    0xb8(%rsi), %rax
        mulq     0xc0(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    0xb0(%rsi), %rax
        mulq     0xd0(%rsi)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xb8(%rsi), %rax
        mulq     0xc8(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0xc0(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xb8(%rsi), %rax
        mulq     0xd0(%rsi)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xc0(%rsi), %rax
        mulq     0xc8(%rsi)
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
        movq    0xc8(%rsi), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xc0(%rsi), %rax
        mulq     0xd0(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xc8(%rsi), %rax
        mulq     0xd0(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0xd0(%rsi), %rax
        imulq   %rax, %rax
        addq    %r8, %rax
        movq    0x238(%rsp), %r8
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
        adcq    0x1f8(%rsp), %r8
        adcq    0x200(%rsp), %r9
        adcq    0x208(%rsp), %r10
        adcq    0x210(%rsp), %r11
        adcq    0x218(%rsp), %r12
        adcq    0x220(%rsp), %r13
        adcq    0x228(%rsp), %r14
        adcq    0x230(%rsp), %r15
        adcq    $0xfffffffffffffe00, %rdx
        cmc
        sbbq    $0x0, %r8
        movq    %r8, (%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x10(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x18(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x20(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x28(%rsp)
        sbbq    $0x0, %r14
        movq    %r14, 0x30(%rsp)
        sbbq    $0x0, %r15
        movq    %r15, 0x38(%rsp)
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0x40(%rsp)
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
        movq    0x48(%rsi), %rax
        mulq    %rax
        movq    %rax, 0x1f8(%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0x48(%rsi), %rax
        mulq     0x50(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r11
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    %r9, 0x200(%rsp)
        xorq    %r12, %r12
        movq    0x50(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x48(%rsi), %rax
        mulq     0x58(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r12
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    %r10, 0x208(%rsp)
        movq    0x48(%rsi), %rax
        mulq     0x60(%rsi)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsi), %rax
        mulq     0x58(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    %r11, 0x210(%rsp)
        movq    0x48(%rsi), %rax
        mulq     0x68(%rsi)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsi), %rax
        mulq     0x60(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0x58(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    %r12, 0x218(%rsp)
        movq    0x48(%rsi), %rax
        mulq     0x70(%rsi)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsi), %rax
        mulq     0x68(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        movq    0x58(%rsi), %rax
        mulq     0x60(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0x0, %r15
        movq    %r13, 0x220(%rsp)
        movq    0x48(%rsi), %rax
        mulq     0x78(%rsi)
        xorq    %r8, %r8
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsi), %rax
        mulq     0x70(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        movq    0x58(%rsi), %rax
        mulq     0x68(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r8, %r8
        addq    %rbx, %r14
        adcq    %rcx, %r15
        adcq    $0x0, %r8
        movq    0x60(%rsi), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    %r14, 0x228(%rsp)
        movq    0x48(%rsi), %rax
        mulq     0x80(%rsi)
        xorq    %r9, %r9
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsi), %rax
        mulq     0x78(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0x58(%rsi), %rax
        mulq     0x70(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0x60(%rsi), %rax
        mulq     0x68(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r9, %r9
        addq    %rbx, %r15
        adcq    %rcx, %r8
        adcq    $0x0, %r9
        movq    %r15, 0x230(%rsp)
        movq    0x48(%rsi), %rax
        mulq     0x88(%rsi)
        xorq    %r10, %r10
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsi), %rax
        mulq     0x80(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0x58(%rsi), %rax
        mulq     0x78(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0x60(%rsi), %rax
        mulq     0x70(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r10, %r10
        addq    %rbx, %r8
        adcq    %rcx, %r9
        adcq    $0x0, %r10
        movq    0x68(%rsi), %rax
        mulq    %rax
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    %r8, 0x238(%rsp)
        movq    0x50(%rsi), %rax
        mulq     0x88(%rsi)
        xorq    %r11, %r11
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x58(%rsi), %rax
        mulq     0x80(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0x60(%rsi), %rax
        mulq     0x78(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0x68(%rsi), %rax
        mulq     0x70(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r11, %r11
        addq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rsi), %rax
        mulq     0x88(%rsi)
        xorq    %r12, %r12
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x60(%rsi), %rax
        mulq     0x80(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        movq    0x68(%rsi), %rax
        mulq     0x78(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r12, %r12
        addq    %rbx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        movq    0x70(%rsi), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x60(%rsi), %rax
        mulq     0x88(%rsi)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x68(%rsi), %rax
        mulq     0x80(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        movq    0x70(%rsi), %rax
        mulq     0x78(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    0x68(%rsi), %rax
        mulq     0x88(%rsi)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x70(%rsi), %rax
        mulq     0x80(%rsi)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0x78(%rsi), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x70(%rsi), %rax
        mulq     0x88(%rsi)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x78(%rsi), %rax
        mulq     0x80(%rsi)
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
        movq    0x80(%rsi), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x78(%rsi), %rax
        mulq     0x88(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x80(%rsi), %rax
        mulq     0x88(%rsi)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x88(%rsi), %rax
        imulq   %rax, %rax
        addq    %r8, %rax
        movq    0x238(%rsp), %r8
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
        adcq    0x1f8(%rsp), %r8
        adcq    0x200(%rsp), %r9
        adcq    0x208(%rsp), %r10
        adcq    0x210(%rsp), %r11
        adcq    0x218(%rsp), %r12
        adcq    0x220(%rsp), %r13
        adcq    0x228(%rsp), %r14
        adcq    0x230(%rsp), %r15
        adcq    $0xfffffffffffffe00, %rdx
        cmc
        sbbq    $0x0, %r8
        movq    %r8, 0x120(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x128(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x130(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x138(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x140(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x148(%rsp)
        sbbq    $0x0, %r14
        movq    %r14, 0x150(%rsp)
        sbbq    $0x0, %r15
        movq    %r15, 0x158(%rsp)
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0x160(%rsp)
        movq    0x90(%rsp), %rax
        mulq     0xd8(%rsp)
        movq    %rax, 0x1f8(%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0x90(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x98(%rsp), %rax
        mulq     0xd8(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    %r9, 0x200(%rsp)
        xorq    %r12, %r12
        movq    0x90(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x98(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xa0(%rsp), %rax
        mulq     0xd8(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    %r10, 0x208(%rsp)
        xorq    %r13, %r13
        movq    0x90(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x98(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0xa0(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0xa8(%rsp), %rax
        mulq     0xd8(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    %r11, 0x210(%rsp)
        xorq    %r14, %r14
        movq    0x90(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x98(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xa0(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xa8(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xb0(%rsp), %rax
        mulq     0xd8(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    %r12, 0x218(%rsp)
        xorq    %r15, %r15
        movq    0x90(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x98(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0xa0(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0xa8(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0xb0(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0xb8(%rsp), %rax
        mulq     0xd8(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    %r13, 0x220(%rsp)
        xorq    %r8, %r8
        movq    0x90(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        movq    0x98(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xa0(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xa8(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xb0(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xb8(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xc0(%rsp), %rax
        mulq     0xd8(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    %r14, 0x228(%rsp)
        xorq    %r9, %r9
        movq    0x90(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    %r9, %r9
        movq    0x98(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0xa0(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0xa8(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0xb0(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0xb8(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0xc0(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    0xc8(%rsp), %rax
        mulq     0xd8(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        adcq    $0x0, %r9
        movq    %r15, 0x230(%rsp)
        xorq    %r10, %r10
        movq    0x90(%rsp), %rax
        mulq     0x118(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %r10, %r10
        movq    0x98(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0xa0(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0xa8(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0xb0(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0xb8(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0xc0(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0xc8(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    0xd0(%rsp), %rax
        mulq     0xd8(%rsp)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    %r8, 0x238(%rsp)
        xorq    %r11, %r11
        movq    0x98(%rsp), %rax
        mulq     0x118(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    0xa0(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0xa8(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0xb0(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0xb8(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0xc0(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0xc8(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    0xd0(%rsp), %rax
        mulq     0xe0(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        xorq    %r12, %r12
        movq    0xa0(%rsp), %rax
        mulq     0x118(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0xa8(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xb0(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xb8(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xc0(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xc8(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xd0(%rsp), %rax
        mulq     0xe8(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorq    %r13, %r13
        movq    0xa8(%rsp), %rax
        mulq     0x118(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0xb0(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0xb8(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0xc0(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0xc8(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0xd0(%rsp), %rax
        mulq     0xf0(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        xorq    %r14, %r14
        movq    0xb0(%rsp), %rax
        mulq     0x118(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0xb8(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xc0(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xc8(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xd0(%rsp), %rax
        mulq     0xf8(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorq    %r15, %r15
        movq    0xb8(%rsp), %rax
        mulq     0x118(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0xc0(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0xc8(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0xd0(%rsp), %rax
        mulq     0x100(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        xorq    %r8, %r8
        movq    0xc0(%rsp), %rax
        mulq     0x118(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        movq    0xc8(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xd0(%rsp), %rax
        mulq     0x108(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xc8(%rsp), %rax
        mulq     0x118(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0xd0(%rsp), %rax
        mulq     0x110(%rsp)
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0xd0(%rsp), %rax
        imulq   0x118(%rsp), %rax
        addq    %r8, %rax
        movq    0x238(%rsp), %r8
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
        adcq    0x1f8(%rsp), %r8
        adcq    0x200(%rsp), %r9
        adcq    0x208(%rsp), %r10
        adcq    0x210(%rsp), %r11
        adcq    0x218(%rsp), %r12
        adcq    0x220(%rsp), %r13
        adcq    0x228(%rsp), %r14
        adcq    0x230(%rsp), %r15
        adcq    $0xfffffffffffffe00, %rdx
        cmc
        sbbq    $0x0, %r8
        movq    %r8, 0x90(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x98(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xa0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xa8(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0xb0(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0xb8(%rsp)
        sbbq    $0x0, %r14
        movq    %r14, 0xc0(%rsp)
        sbbq    $0x0, %r15
        movq    %r15, 0xc8(%rsp)
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0xd0(%rsp)
        movq    (%rsi), %rax
        mulq     0x120(%rsp)
        movq    %rax, 0x1f8(%rsp)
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
        movq    %r9, 0x200(%rsp)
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
        movq    %r10, 0x208(%rsp)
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
        movq    %r11, 0x210(%rsp)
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
        movq    %r12, 0x218(%rsp)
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
        movq    %r13, 0x220(%rsp)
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
        movq    %r14, 0x228(%rsp)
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
        movq    %r15, 0x230(%rsp)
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
        movq    %r8, 0x238(%rsp)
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
        movq    0x238(%rsp), %r8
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
        addq    0x1f8(%rsp), %r8
        adcq    0x200(%rsp), %r9
        adcq    0x208(%rsp), %r10
        adcq    0x210(%rsp), %r11
        adcq    0x218(%rsp), %r12
        adcq    0x220(%rsp), %r13
        adcq    0x228(%rsp), %r14
        adcq    0x230(%rsp), %r15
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
        movq    0x90(%rsp), %rax
        mulq    %rax
        movq    %rax, 0x1f8(%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0x90(%rsp), %rax
        mulq     0x98(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r11
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    %r9, 0x200(%rsp)
        xorq    %r12, %r12
        movq    0x98(%rsp), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x90(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r12
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    %r10, 0x208(%rsp)
        movq    0x90(%rsp), %rax
        mulq     0xa8(%rsp)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsp), %rax
        mulq     0xa0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    %r11, 0x210(%rsp)
        movq    0x90(%rsp), %rax
        mulq     0xb0(%rsp)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0xa0(%rsp), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    %r12, 0x218(%rsp)
        movq    0x90(%rsp), %rax
        mulq     0xb8(%rsp)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        movq    0xa0(%rsp), %rax
        mulq     0xa8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0x0, %r15
        movq    %r13, 0x220(%rsp)
        movq    0x90(%rsp), %rax
        mulq     0xc0(%rsp)
        xorq    %r8, %r8
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        movq    0xa0(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r8, %r8
        addq    %rbx, %r14
        adcq    %rcx, %r15
        adcq    $0x0, %r8
        movq    0xa8(%rsp), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    %r14, 0x228(%rsp)
        movq    0x90(%rsp), %rax
        mulq     0xc8(%rsp)
        xorq    %r9, %r9
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0xa0(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0xa8(%rsp), %rax
        mulq     0xb0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r9, %r9
        addq    %rbx, %r15
        adcq    %rcx, %r8
        adcq    $0x0, %r9
        movq    %r15, 0x230(%rsp)
        movq    0x90(%rsp), %rax
        mulq     0xd0(%rsp)
        xorq    %r10, %r10
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x98(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0xa0(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0xa8(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r10, %r10
        addq    %rbx, %r8
        adcq    %rcx, %r9
        adcq    $0x0, %r10
        movq    0xb0(%rsp), %rax
        mulq    %rax
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    %r8, 0x238(%rsp)
        movq    0x98(%rsp), %rax
        mulq     0xd0(%rsp)
        xorq    %r11, %r11
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xa0(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0xa8(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0xb0(%rsp), %rax
        mulq     0xb8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r11, %r11
        addq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    $0x0, %r11
        movq    0xa0(%rsp), %rax
        mulq     0xd0(%rsp)
        xorq    %r12, %r12
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xa8(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        movq    0xb0(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r12, %r12
        addq    %rbx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        movq    0xb8(%rsp), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xa8(%rsp), %rax
        mulq     0xd0(%rsp)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xb0(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        movq    0xb8(%rsp), %rax
        mulq     0xc0(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    0xb0(%rsp), %rax
        mulq     0xd0(%rsp)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xb8(%rsp), %rax
        mulq     0xc8(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0xc0(%rsp), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xb8(%rsp), %rax
        mulq     0xd0(%rsp)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0xc0(%rsp), %rax
        mulq     0xc8(%rsp)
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
        movq    0xc8(%rsp), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xc0(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0xc8(%rsp), %rax
        mulq     0xd0(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0xd0(%rsp), %rax
        imulq   %rax, %rax
        addq    %r8, %rax
        movq    0x238(%rsp), %r8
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
        adcq    0x1f8(%rsp), %r8
        adcq    0x200(%rsp), %r9
        adcq    0x208(%rsp), %r10
        adcq    0x210(%rsp), %r11
        adcq    0x218(%rsp), %r12
        adcq    0x220(%rsp), %r13
        adcq    0x228(%rsp), %r14
        adcq    0x230(%rsp), %r15
        adcq    $0xfffffffffffffe00, %rdx
        cmc
        sbbq    $0x0, %r8
        movq    %r8, 0x168(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x170(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x178(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x180(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x188(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x190(%rsp)
        sbbq    $0x0, %r14
        movq    %r14, 0x198(%rsp)
        sbbq    $0x0, %r15
        movq    %r15, 0x1a0(%rsp)
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0x1a8(%rsp)
        movq    0x48(%rsp), %rax
        mulq    %rax
        movq    %rax, 0x1f8(%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0x48(%rsp), %rax
        mulq     0x50(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r11
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    %r9, 0x200(%rsp)
        xorq    %r12, %r12
        movq    0x50(%rsp), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x48(%rsp), %rax
        mulq     0x58(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r12
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    %r10, 0x208(%rsp)
        movq    0x48(%rsp), %rax
        mulq     0x60(%rsp)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsp), %rax
        mulq     0x58(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    %r11, 0x210(%rsp)
        movq    0x48(%rsp), %rax
        mulq     0x68(%rsp)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsp), %rax
        mulq     0x60(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0x58(%rsp), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    %r12, 0x218(%rsp)
        movq    0x48(%rsp), %rax
        mulq     0x70(%rsp)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        movq    0x58(%rsp), %rax
        mulq     0x60(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0x0, %r15
        movq    %r13, 0x220(%rsp)
        movq    0x48(%rsp), %rax
        mulq     0x78(%rsp)
        xorq    %r8, %r8
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        movq    0x58(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r8, %r8
        addq    %rbx, %r14
        adcq    %rcx, %r15
        adcq    $0x0, %r8
        movq    0x60(%rsp), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    %r14, 0x228(%rsp)
        movq    0x48(%rsp), %rax
        mulq     0x80(%rsp)
        xorq    %r9, %r9
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0x58(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0x60(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r9, %r9
        addq    %rbx, %r15
        adcq    %rcx, %r8
        adcq    $0x0, %r9
        movq    %r15, 0x230(%rsp)
        movq    0x48(%rsp), %rax
        mulq     0x88(%rsp)
        xorq    %r10, %r10
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x50(%rsp), %rax
        mulq     0x80(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0x58(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0x60(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r10, %r10
        addq    %rbx, %r8
        adcq    %rcx, %r9
        adcq    $0x0, %r10
        movq    0x68(%rsp), %rax
        mulq    %rax
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    %r8, 0x238(%rsp)
        movq    0x50(%rsp), %rax
        mulq     0x88(%rsp)
        xorq    %r11, %r11
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x58(%rsp), %rax
        mulq     0x80(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0x60(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0x68(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r11, %r11
        addq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    $0x0, %r11
        movq    0x58(%rsp), %rax
        mulq     0x88(%rsp)
        xorq    %r12, %r12
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x60(%rsp), %rax
        mulq     0x80(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        movq    0x68(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r12, %r12
        addq    %rbx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        movq    0x70(%rsp), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x60(%rsp), %rax
        mulq     0x88(%rsp)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x68(%rsp), %rax
        mulq     0x80(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        movq    0x70(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    0x68(%rsp), %rax
        mulq     0x88(%rsp)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x70(%rsp), %rax
        mulq     0x80(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0x78(%rsp), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x70(%rsp), %rax
        mulq     0x88(%rsp)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x78(%rsp), %rax
        mulq     0x80(%rsp)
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
        movq    0x80(%rsp), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x78(%rsp), %rax
        mulq     0x88(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x80(%rsp), %rax
        mulq     0x88(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x88(%rsp), %rax
        imulq   %rax, %rax
        addq    %r8, %rax
        movq    0x238(%rsp), %r8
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
        adcq    0x1f8(%rsp), %r8
        adcq    0x200(%rsp), %r9
        adcq    0x208(%rsp), %r10
        adcq    0x210(%rsp), %r11
        adcq    0x218(%rsp), %r12
        adcq    0x220(%rsp), %r13
        adcq    0x228(%rsp), %r14
        adcq    0x230(%rsp), %r15
        adcq    $0xfffffffffffffe00, %rdx
        cmc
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
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0x88(%rsp)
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
        movq    0x120(%rsp), %rax
        mulq    %rax
        movq    %rax, 0x1f8(%rsp)
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0x120(%rsp), %rax
        mulq     0x128(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r11
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0x0, %r11
        movq    %r9, 0x200(%rsp)
        xorq    %r12, %r12
        movq    0x128(%rsp), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x120(%rsp), %rax
        mulq     0x130(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r12
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    %r10, 0x208(%rsp)
        movq    0x120(%rsp), %rax
        mulq     0x138(%rsp)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x128(%rsp), %rax
        mulq     0x130(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    %r11, 0x210(%rsp)
        movq    0x120(%rsp), %rax
        mulq     0x140(%rsp)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x128(%rsp), %rax
        mulq     0x138(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0x130(%rsp), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    %r12, 0x218(%rsp)
        movq    0x120(%rsp), %rax
        mulq     0x148(%rsp)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x128(%rsp), %rax
        mulq     0x140(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        movq    0x130(%rsp), %rax
        mulq     0x138(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r15
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r15, %r15
        addq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    $0x0, %r15
        movq    %r13, 0x220(%rsp)
        movq    0x120(%rsp), %rax
        mulq     0x150(%rsp)
        xorq    %r8, %r8
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x128(%rsp), %rax
        mulq     0x148(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        movq    0x130(%rsp), %rax
        mulq     0x140(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r8
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r8, %r8
        addq    %rbx, %r14
        adcq    %rcx, %r15
        adcq    $0x0, %r8
        movq    0x138(%rsp), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    %r14, 0x228(%rsp)
        movq    0x120(%rsp), %rax
        mulq     0x158(%rsp)
        xorq    %r9, %r9
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x128(%rsp), %rax
        mulq     0x150(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0x130(%rsp), %rax
        mulq     0x148(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        movq    0x138(%rsp), %rax
        mulq     0x140(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r9
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r9, %r9
        addq    %rbx, %r15
        adcq    %rcx, %r8
        adcq    $0x0, %r9
        movq    %r15, 0x230(%rsp)
        movq    0x120(%rsp), %rax
        mulq     0x160(%rsp)
        xorq    %r10, %r10
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x128(%rsp), %rax
        mulq     0x158(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0x130(%rsp), %rax
        mulq     0x150(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        movq    0x138(%rsp), %rax
        mulq     0x148(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r10
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r10, %r10
        addq    %rbx, %r8
        adcq    %rcx, %r9
        adcq    $0x0, %r10
        movq    0x140(%rsp), %rax
        mulq    %rax
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0x0, %r10
        movq    %r8, 0x238(%rsp)
        movq    0x128(%rsp), %rax
        mulq     0x160(%rsp)
        xorq    %r11, %r11
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x130(%rsp), %rax
        mulq     0x158(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0x138(%rsp), %rax
        mulq     0x150(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        movq    0x140(%rsp), %rax
        mulq     0x148(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r11
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r11, %r11
        addq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    $0x0, %r11
        movq    0x130(%rsp), %rax
        mulq     0x160(%rsp)
        xorq    %r12, %r12
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x138(%rsp), %rax
        mulq     0x158(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        movq    0x140(%rsp), %rax
        mulq     0x150(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r12
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r12, %r12
        addq    %rbx, %r10
        adcq    %rcx, %r11
        adcq    $0x0, %r12
        movq    0x148(%rsp), %rax
        mulq    %rax
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x138(%rsp), %rax
        mulq     0x160(%rsp)
        xorq    %r13, %r13
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x140(%rsp), %rax
        mulq     0x158(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        movq    0x148(%rsp), %rax
        mulq     0x150(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r13
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r13, %r13
        addq    %rbx, %r11
        adcq    %rcx, %r12
        adcq    $0x0, %r13
        movq    0x140(%rsp), %rax
        mulq     0x160(%rsp)
        xorq    %r14, %r14
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x148(%rsp), %rax
        mulq     0x158(%rsp)
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        adcq    $0x0, %r14
        addq    %rbx, %rbx
        adcq    %rcx, %rcx
        adcq    %r14, %r14
        addq    %rbx, %r12
        adcq    %rcx, %r13
        adcq    $0x0, %r14
        movq    0x150(%rsp), %rax
        mulq    %rax
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x148(%rsp), %rax
        mulq     0x160(%rsp)
        xorq    %r15, %r15
        movq    %rax, %rbx
        movq    %rdx, %rcx
        movq    0x150(%rsp), %rax
        mulq     0x158(%rsp)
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
        movq    0x158(%rsp), %rax
        mulq    %rax
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x150(%rsp), %rax
        mulq     0x160(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        adcq    $0x0, %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0x0, %r8
        movq    0x158(%rsp), %rax
        mulq     0x160(%rsp)
        addq    %rax, %rax
        adcq    %rdx, %rdx
        addq    %rax, %r15
        adcq    %rdx, %r8
        movq    0x160(%rsp), %rax
        imulq   %rax, %rax
        addq    %r8, %rax
        movq    0x238(%rsp), %r8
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
        adcq    0x1f8(%rsp), %r8
        adcq    0x200(%rsp), %r9
        adcq    0x208(%rsp), %r10
        adcq    0x210(%rsp), %r11
        adcq    0x218(%rsp), %r12
        adcq    0x220(%rsp), %r13
        adcq    0x228(%rsp), %r14
        adcq    0x230(%rsp), %r15
        adcq    $0xfffffffffffffe00, %rdx
        cmc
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
        sbbq    $0x0, %rdx
        andq    $0x1ff, %rdx
        movq    %rdx, 0x88(%rsp)
        movq    0x168(%rsp), %rax
        mulq     0x90(%rsp)
        movq    %rax, 0x1f8(%rsp)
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
        movq    %r9, 0x200(%rsp)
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
        movq    %r10, 0x208(%rsp)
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
        movq    %r11, 0x210(%rsp)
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
        movq    %r12, 0x218(%rsp)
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
        movq    %r13, 0x220(%rsp)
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
        movq    %r14, 0x228(%rsp)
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
        movq    %r15, 0x230(%rsp)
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
        movq    %r8, 0x238(%rsp)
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
        movq    0x238(%rsp), %r8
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
        addq    0x1f8(%rsp), %r8
        adcq    0x200(%rsp), %r9
        adcq    0x208(%rsp), %r10
        adcq    0x210(%rsp), %r11
        adcq    0x218(%rsp), %r12
        adcq    0x220(%rsp), %r13
        adcq    0x228(%rsp), %r14
        adcq    0x230(%rsp), %r15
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
        CFI_INC_RSP(576)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jmixadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jmixadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(504)
        movq    %rdx, %rcx
        movq    %rdi, 0x1b0(%rsp)
        movq    %rsi, 0x1b8(%rsp)
        movq    %rcx, 0x1c0(%rsp)
        leaq    (%rsp), %rdi
        leaq    0x90(%rsi), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
        leaq    0x48(%rcx), %rdx
        leaq    0x48(%rsp), %rdi
        leaq    0x90(%rsi), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
        leaq    (%rcx), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
        leaq    0x48(%rsp), %rdx
        leaq    0x48(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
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
        leaq    0xd8(%rsp), %rdi
        leaq    0x168(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
        leaq    (%rsp), %rdi
        leaq    0x48(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
        leaq    (%rsi), %rdx
        leaq    0x120(%rsp), %rdi
        leaq    0xd8(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
        leaq    0x90(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0xd8(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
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
        leaq    0x90(%rsi), %rdx
        leaq    0x168(%rsp), %rdi
        leaq    0x168(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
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
        leaq    0x48(%rsi), %rdx
        leaq    0xd8(%rsp), %rdi
        leaq    0xd8(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
        leaq    0x120(%rsp), %rdx
        leaq    0x120(%rsp), %rdi
        leaq    0x48(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        movq    0x1b0(%rsp), %rdi
        movq    0x1b8(%rsp), %rsi
        movq    0x1c0(%rsp), %rcx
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
        movl    $1, %ebx
        cmovzq  %rbx, %rax
        movq    %rax, 0x90(%rdi)
        movq    0x170(%rsp), %rax
        movl    $0, %ebx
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
        CFI_INC_RSP(504)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521:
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
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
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
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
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
        jne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9:
        CFI_START
        movq    0x40(%rsi), %rcx
        movq    $0xfffffffffffffe00, %rax
        orq     %rcx, %rax
        movq    %rax, 0x40(%rdi)
        shrq    $0x9, %rcx
        addq    $0x1, %rcx
        movabsq $0x449048e16ec79bf7, %rax
        mulq    %rcx
        movq    %rax, %r8
        movq    %rdx, %r9
        movabsq $0xc44a36477663b851, %rax
        mulq    %rcx
        xorq    %r10, %r10
        addq    %rax, %r9
        adcq    %rdx, %r10
        movabsq $0x8033feb708f65a2f, %rax
        mulq    %rcx
        xorq    %r11, %r11
        addq    %rax, %r10
        adcq    %rdx, %r11
        movabsq $0xae79787c40d06994, %rax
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
        movabsq $0x449048e16ec79bf7, %r8
        andq    %rdx, %r8
        movabsq $0xc44a36477663b851, %r9
        andq    %rdx, %r9
        movabsq $0x8033feb708f65a2f, %r10
        andq    %rdx, %r10
        movabsq $0xae79787c40d06994, %r11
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521:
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
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521:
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
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y (9 little-endian words each), 4608
// bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table), 4608
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

        .balign 16
S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table):

// 1 * G

        .quad   0xf97e7e31c2e5bd66, 0x3348b3c1856a429b
        .quad   0xfe1dc127a2ffa8de, 0xa14b5e77efe75928
        .quad   0xf828af606b4d3dba, 0x9c648139053fb521
        .quad   0x9e3ecb662395b442, 0x858e06b70404e9cd
        .quad   0x00000000000000c6, 0x88be94769fd16650
        .quad   0x353c7086a272c240, 0xc550b9013fad0761
        .quad   0x97ee72995ef42640, 0x17afbd17273e662c
        .quad   0x98f54449579b4468, 0x5c8a5fb42c7d1bd9
        .quad   0x39296a789a3bc004, 0x0000000000000118

// 3 * G

        .quad   0xa5919d2ede37ad7d, 0xaeb490862c32ea05
        .quad   0x1da6bd16b59fe21b, 0xad3f164a3a483205
        .quad   0xe5ad7a112d7a8dd1, 0xb52a6e5b123d9ab9
        .quad   0xd91d6a64b5959479, 0x3d352443de29195d
        .quad   0x00000000000001a7, 0x5f588ca1ee86c0e5
        .quad   0xf105c9bc93a59042, 0x2d5aced1dec3c70c
        .quad   0x2e2dd4cf8dc575b0, 0xd2f8ab1fa355ceec
        .quad   0xf1557fa82a9d0317, 0x979f86c6cab814f2
        .quad   0x9b03b97dfa62ddd9, 0x000000000000013e

// 5 * G

        .quad   0xd5ab5096ec8f3078, 0x29d7e1e6d8931738
        .quad   0x7112feaf137e79a3, 0x383c0c6d5e301423
        .quad   0xcf03dab8f177ace4, 0x7a596efdb53f0d24
        .quad   0x3dbc3391c04eb0bf, 0x2bf3c52927a432c7
        .quad   0x0000000000000065, 0x173cc3e8deb090cb
        .quad   0xd1f007257354f7f8, 0x311540211cf5ff79
        .quad   0xbb6897c9072cf374, 0xedd817c9a0347087
        .quad   0x1cd8fe8e872e0051, 0x8a2b73114a811291
        .quad   0xe6ef1bdd6601d6ec, 0x000000000000015b

// 7 * G

        .quad   0x01cead882816ecd4, 0x6f953f50fdc2619a
        .quad   0xc9a6df30dce3bbc4, 0x8c308d0abfc698d8
        .quad   0xf018d2c2f7114c5d, 0x5f22e0e8f5483228
        .quad   0xeeb65fda0b073a0c, 0xd5d1d99d5b7f6346
        .quad   0x0000000000000056, 0x5c6b8bc90525251b
        .quad   0x9e76712a5ddefc7b, 0x9523a34591ce1a5f
        .quad   0x6bd0f293cdec9e2b, 0x71dbd98a26cbde55
        .quad   0xb5c582d02824f0dd, 0xd1d8317a39d68478
        .quad   0x2d1b7d9baaa2a110, 0x000000000000003d

// 9 * G

        .quad   0x1f45627967cbe207, 0x4f50babd85cd2866
        .quad   0xf3c556df725a318f, 0x7429e1396134da35
        .quad   0x2c4ab145b8c6b665, 0xed34541b98874699
        .quad   0xa2f5bf157156d488, 0x5389e359e1e21826
        .quad   0x0000000000000158, 0x3aa0ea86b9ad2a4e
        .quad   0x736c2ae928880f34, 0x0ff56ecf4abfd87d
        .quad   0x0d69e5756057ac84, 0xc825ba263ddb446e
        .quad   0x3088a654ee1cebb6, 0x0b55557a27ae938e
        .quad   0x2e618c9a8aedf39f, 0x000000000000002a

// 11 * G

        .quad   0xecc0e02dda0cdb9a, 0x015c024fa4c9a902
        .quad   0xd19b1aebe3191085, 0xf3dbc5332663da1b
        .quad   0x43ef2c54f2991652, 0xed5dc7ed7c178495
        .quad   0x6f1a39573b4315cf, 0x75841259fdedff54
        .quad   0x000000000000008a, 0x58874f92ce48c808
        .quad   0xdcac80e3f4819b5d, 0x3892331914a95336
        .quad   0x1bc8a90e8b42a4ab, 0xed2e95d4e0b9b82b
        .quad   0x3add566210bd0493, 0x9d0ca877054fb229
        .quad   0xfb303fcbba212984, 0x0000000000000096

// 13 * G

        .quad   0x1887848d32fbcda7, 0x4bec3b00ab38eff8
        .quad   0x3550a5e79ab88ee9, 0x32c45908e03c996a
        .quad   0x4eedd2beaf5b8661, 0x93f736cde1b4c238
        .quad   0xd7865d2b4924861a, 0x3e98f984c396ad9c
        .quad   0x000000000000007e, 0x291a01fb022a71c9
        .quad   0x6199eaaf9117e9f7, 0x26dfdd351cbfbbc3
        .quad   0xc1bd5d5838bc763f, 0x9c7a67ae5c1e212a
        .quad   0xced50a386d5421c6, 0x1a1926daa3ed5a08
        .quad   0xee58eb6d781feda9, 0x0000000000000108

// 15 * G

        .quad   0xe9afe337bcb8db55, 0x9b8d96981e3f92bd
        .quad   0x7875bd1c8fc0331d, 0xb91cce27dbd00ffe
        .quad   0xd697b532df128e11, 0xb8fbcc30b40a0852
        .quad   0x41558fc546d4300f, 0x6ad89abcb92465f0
        .quad   0x000000000000006b, 0x56343480a1475465
        .quad   0x46fd90cc446abdd9, 0x2148e2232c96c992
        .quad   0x7e9062c899470a80, 0x4b62106997485ed5
        .quad   0xdf0496a9bad20cba, 0x7ce64d2333edbf63
        .quad   0x68da271571391d6a, 0x00000000000001b4

// 17 * G

        .quad   0x76f817a853110ae0, 0xf8c3042af0d1a410
        .quad   0xdf4e799b5681380f, 0x760a69e674fe0287
        .quad   0xd66524f269250858, 0x99ee9e269fa2b3b4
        .quad   0xa0b874645923906a, 0x0ddb707f130eda13
        .quad   0x00000000000001b0, 0x35b9cb7c70e64647
        .quad   0xe6905594c2b755f5, 0xd2f6757f16adf420
        .quad   0xf9da564ef6dd0bf0, 0x8d68ac2b22a1323d
        .quad   0xb799534cf69910a9, 0xc111d4e4aeddd106
        .quad   0x683f1d7db16576db, 0x0000000000000085

// 19 * G

        .quad   0x78ff0b2418d6a19b, 0xfecf431e725bbde4
        .quad   0x9232557d7a45970d, 0xfa3b309636266967
        .quad   0xfff0acdb3790e7f1, 0x45b77e0755df547e
        .quad   0xc0f948c2d5a1a072, 0x8dcce486419c3487
        .quad   0x0000000000000099, 0xa9091a695bfd0575
        .quad   0xf5a4d89ea9fbfe44, 0xb0ec39991631c377
        .quad   0x73ad963ff2eb8cf9, 0xcc50eee365457727
        .quad   0x67d28aee2b7bcf4a, 0xc3942497535b245d
        .quad   0xd5da0626a021ed5c, 0x0000000000000137

// 21 * G

        .quad   0x42ef399693c8c9ed, 0x37ac920393a46d2d
        .quad   0xd9497eaed827d75b, 0x46257eae4d62a309
        .quad   0x19523e759c467fa9, 0x268bb98c2ed15e98
        .quad   0x3cc8550859ed3b10, 0xcbb2c11a742bd2fb
        .quad   0x00000000000001a1, 0xe60bc43c9cba4df5
        .quad   0x7c9b0f17649ccb61, 0xbeb43a372c63eec5
        .quad   0xdf741a53da483295, 0x180a296f6bafa7f7
        .quad   0xe83c0059c5193e6c, 0x2c12da7c5e40ce62
        .quad   0x209d7d4f8eeb3d48, 0x000000000000011a

// 23 * G

        .quad   0xa1c6a5ece2af535c, 0x07e1f1ac26ae5806
        .quad   0xe9e3f8e9a5ec53e2, 0x1f6f83fc9af5b0af
        .quad   0x490d234d0cdd4510, 0xee7a39ba785fb282
        .quad   0xdb1cacec5f547b8e, 0x0b275d7290159376
        .quad   0x00000000000001ae, 0xd815c3536fa0d000
        .quad   0x213b4450a8d23856, 0x3c27b27bb07dd0c2
        .quad   0x10843361ee97fcf4, 0xb431647844c2dc0e
        .quad   0x7d759ff890d05832, 0x68a2858fc068471c
        .quad   0xc97a825e53853806, 0x00000000000000f2

// 25 * G

        .quad   0x3f8c2460bf70ace0, 0xe41e0eb1c25d3fb1
        .quad   0x56e87e2aa648ff27, 0xa91856917c36ee4d
        .quad   0x1c772c8c5499994a, 0x0073102651b107b1
        .quad   0xa35874a6f5dff9d2, 0xe84c6d5c5a9a1834
        .quad   0x0000000000000154, 0x4325bce404c78230
        .quad   0xeede2a54672e6b6d, 0xd1e2370a6a5972f5
        .quad   0xdee3543572fbc1a0, 0xf66c2888151666a6
        .quad   0x15a923eb0022a0c7, 0xe22a28f80bb60d3f
        .quad   0x0fdce9171910473a, 0x00000000000000cd

// 27 * G

        .quad   0x357643017002d68b, 0xb215604492ec4568
        .quad   0x51353aeda0d3163c, 0x80b2123da719d483
        .quad   0x33f35187e135854d, 0x8739535d0e4f862c
        .quad   0x62a4d4eb889e646f, 0x373edf8218f9b6a7
        .quad   0x0000000000000160, 0xf3e6aeca5d90b740
        .quad   0x463ffe709d45acb3, 0x13b874f4a8bb572e
        .quad   0x1efa491ed92ebc54, 0x4a56f78e1a1b2201
        .quad   0x9fd193c5cf52c3bb, 0xe5828401ac06a3fa
        .quad   0x597050014dcfe1c5, 0x00000000000000f1

// 29 * G

        .quad   0x2c3927618eda25dc, 0xf33d8595d51f6d96
        .quad   0x4003ab8e847ffb9e, 0x5ca9bc06876d7291
        .quad   0x28bef38f7664a130, 0xf9f45131e86265ec
        .quad   0xb3c1fbfcb65a085f, 0xc644d6c94b68287d
        .quad   0x0000000000000174, 0x187bbbc4821a0c30
        .quad   0x0679927c26ebbfbd, 0x50c2732d706d303f
        .quad   0xbe0e21952ce0d90b, 0xb5cf5eb795ad34b7
        .quad   0x0233ef8fcb6441fc, 0x05acc95b41b7b782
        .quad   0xf3a7c2f87f419e68, 0x000000000000011a

// 31 * G

        .quad   0x2257d0e0c16a8803, 0x0dcfb5e488e24812
        .quad   0xfc14c1ac09cd6b22, 0xd65543a904c9d429
        .quad   0x7260a83ca5e7726c, 0xb574589657c2a661
        .quad   0x006a58cdb7307b7d, 0xe9920cf30f0c6615
        .quad   0x00000000000000d8, 0xca4677c739792d19
        .quad   0xaa1bd97c7b54318a, 0x139a868cae4cc263
        .quad   0xf76b8c3244d14790, 0x0aefb72cbed1aa30
        .quad   0x8b5406328f10c806, 0xdf09c13a214a30ec
        .quad   0xb023b5454a663987, 0x0000000000000127

// 33 * G

        .quad   0x5ea2e1fc649f308d, 0xa5ec59186b2ed12d
        .quad   0xe9a519a57aa53ac2, 0xabdbea7e2b77ef1a
        .quad   0xf381421a74236df0, 0x52086d482be92613
        .quad   0x8c76eb4e3c76f58e, 0x4195f0978fb969e6
        .quad   0x0000000000000028, 0x6be95a3dd3e11c4d
        .quad   0x88effd5c228b58f3, 0x00bd7216c16deb3a
        .quad   0xe7656ecbf3d138bf, 0x9e016769614ac5f2
        .quad   0x24d513abe063c663, 0x7b7a3bc869056d3a
        .quad   0x43eb08c656dc636b, 0x000000000000007e

// 35 * G

        .quad   0xdc1039c9ccd7d718, 0xa92ff614b5dcc8d8
        .quad   0xee4a618608f6b2ce, 0xb4806c84fda74023
        .quad   0xc4a780b56f97392b, 0xa267a642b593e0bf
        .quad   0x398b62069e0ba392, 0xc300757549630a78
        .quad   0x00000000000000dd, 0x3eb1d3ef241e07f4
        .quad   0xdeba4db422640a4d, 0x5c212522ee69e797
        .quad   0x9ab1178bd2c70142, 0x462796591a31db50
        .quad   0xa510936cb5d85bcf, 0x1b83431f0c30dbbf
        .quad   0xbd2d07f6ac7fc5cc, 0x00000000000000c1

// 37 * G

        .quad   0xf1ac4d59b557a36f, 0x8c64e76ae4780273
        .quad   0x0e58e26ee0980df2, 0xbd445763a2885604
        .quad   0x29ed0ae6af9d5749, 0xc35c5d56c1d59e42
        .quad   0x39e798352ded5867, 0x4f64a6c21832b671
        .quad   0x0000000000000094, 0x312bf98394fb2a03
        .quad   0x31a4be4056988296, 0xb85c564995a057c3
        .quad   0xdcbdbc2471c83f81, 0x26317da6b7991305
        .quad   0xfe4e6ff21865f859, 0x0c4b9624f26cb192
        .quad   0xb7ee1b02028ab741, 0x0000000000000150

// 39 * G

        .quad   0x0b704119ee33b77c, 0x5b4fa1d48083af67
        .quad   0xac0bf434e5fa3179, 0x256b0cc58626a1e2
        .quad   0x38d9fd62359c6ea7, 0x9e9661a49b5b9072
        .quad   0x5264126356a49902, 0xa0b8f411fbad6075
        .quad   0x0000000000000124, 0xd8dcdc61228b61a6
        .quad   0xf212e74b698e40ab, 0xa3caf2415944e762
        .quad   0x18dc59feb96825aa, 0xdc0b1240c690db48
        .quad   0x68937baa8796154c, 0x602a9a406bbd399c
        .quad   0x29616edc7335dce3, 0x0000000000000010

// 41 * G

        .quad   0x8e00ce952624381e, 0xddfda1a522cc2af6
        .quad   0x4c08c3ddc8297bfa, 0x16b931eaf495ccce
        .quad   0x85b85f23864a60c8, 0x52a523e4b28998a6
        .quad   0x63ebfd9d28830825, 0xa140ed79e85e24a7
        .quad   0x0000000000000175, 0xebeb760ec1028ecf
        .quad   0xf75dd758e7f3a3ec, 0x052a6e551fa28ebd
        .quad   0xb39e0e11ecf327da, 0x23de821b22c82111
        .quad   0xab59e580e9ee5632, 0x36f21343ca399be7
        .quad   0x9696d71855e2d4ed, 0x00000000000001b0

// 43 * G

        .quad   0x713e3083224f497e, 0x51f0b62fdee07d20
        .quad   0xa3a74e7a9b3d85ca, 0xfc66ad7aed7d37dd
        .quad   0x8ef0f94438fea396, 0x70678aa2ec1419af
        .quad   0xd55022d90544d8a0, 0x0148a165ec58e4fe
        .quad   0x000000000000018c, 0x895829067683adbf
        .quad   0x94edb92f76b688d2, 0x932d602b547ce17a
        .quad   0x67fd6098879b1cf1, 0x7a3037819f1a0bec
        .quad   0x2677e91db1d144cd, 0xebf7a83c7aa3bf24
        .quad   0xbbaa1f099e78869a, 0x000000000000010a

// 45 * G

        .quad   0xa32dec600fc95c1a, 0xc2954607b66b70c4
        .quad   0xdc8ea1ace5703f0f, 0x79189b7df8a1f2d9
        .quad   0x7b2df5e3f1972867, 0x7a58f7f28c147cc0
        .quad   0x79596b8fff2bc020, 0x69d186aca09e53b8
        .quad   0x0000000000000049, 0x9498a7cd000903a9
        .quad   0x3463f5d90b37564f, 0xe6ed9e879be328e1
        .quad   0xb8d5b2802eadae85, 0x35584a1bbcdb40a9
        .quad   0x15862a4232708841, 0x4d6ac21f3149fc7b
        .quad   0x1ec9b50cd8d3847d, 0x00000000000001e8

// 47 * G

        .quad   0x2fda63c9abd59d11, 0x0a56a130d1ecbb67
        .quad   0x9cee75a3a9c4dd66, 0x381864a0b9e922ac
        .quad   0x97233106c71dd0b2, 0xe4e4fe2714033ff8
        .quad   0x9cf5083ecc35882c, 0xe31f8907048afd5f
        .quad   0x00000000000000af, 0xd3065d2f1d90e1d6
        .quad   0x11ca41599f10673b, 0xebb760f478d825e7
        .quad   0x9276080b904982a6, 0xecea7f3276f06497
        .quad   0x605f079349209f88, 0xb4290cbbb54ff69a
        .quad   0xf95dc8657275fe9d, 0x0000000000000012

// 49 * G

        .quad   0x0c8cb45049efc0ad, 0x7258dab1ac4c04ca
        .quad   0x91d8c84e2e345fa8, 0x6bc2a2df52f62842
        .quad   0xf581b8b111dea9eb, 0x9d45c347ae499839
        .quad   0xcba40a63bbaba0d3, 0xcb98fa3c0b8c1d57
        .quad   0x00000000000000a5, 0x0b9bf46a2c8884b4
        .quad   0x4b963fbfb0b88b1d, 0x0c10f2ceebb72bb4
        .quad   0x5dd9775543d575c2, 0xb072c39d9da8bf83
        .quad   0x749ee467877e5b7e, 0x1409b01bf72e151b
        .quad   0xdc95654090d77b97, 0x0000000000000015

// 51 * G

        .quad   0xa8d916fffbcc9504, 0xfba689ef1d7be2dd
        .quad   0x1321ae1b1054cbc0, 0xc2edfe6af07390df
        .quad   0x3ba316cbf9beea26, 0xfdf9f5bde34fe9ba
        .quad   0x025d93b68145f3cc, 0x395ba51e278415a2
        .quad   0x0000000000000168, 0x8eb9c45edd5c087b
        .quad   0x0600aabed3a89e18, 0x849c36096e3aeba5
        .quad   0x97bc2b68badb600c, 0x24e5b174adeb9b3c
        .quad   0x52dd878f21c480ce, 0x39d9531942d3f579
        .quad   0xcc10f3ca041a2456, 0x0000000000000071

// 53 * G

        .quad   0x6285684cccb69906, 0x08153da9c9880816
        .quad   0xd3af581fba4fe12b, 0x4e210e637209a78e
        .quad   0x27e82f6f948100c4, 0xf8688be916895fb7
        .quad   0x7b3d0ffd310306df, 0xf6e249195ee693f7
        .quad   0x0000000000000143, 0xfd6ddaddd40c7861
        .quad   0x040a3dfbc4abee6a, 0x0f6a7a9de3b4cf8c
        .quad   0x4fdf64f503cf3bb3, 0x35437e8053d10cb1
        .quad   0x7dc73fdde42c2169, 0xc5611a0257510987
        .quad   0x3e8fcc9618eb2a74, 0x0000000000000105

// 55 * G

        .quad   0x84ad7ccebd470f5e, 0x7fe9ab4bda96ac4e
        .quad   0xbe17486b1e0b549a, 0x8cca93917cad27e6
        .quad   0x6472d4028e8da1a1, 0x7cb03e9fd9d0a79d
        .quad   0xb551e4155c6daca9, 0x52fc4b6d310ce7c4
        .quad   0x000000000000004b, 0x7a196cd230a36ef2
        .quad   0xfa03a23006a096ea, 0xd69609e345b53586
        .quad   0x10aa85895c5a084c, 0x00fb114a7dbae155
        .quad   0x619f44311a16a0b6, 0x385ea7907a1a7b2e
        .quad   0x85e54fe81461ae21, 0x0000000000000035

// 57 * G

        .quad   0x3475330a4e9a13e2, 0x8372c8fff95c8450
        .quad   0xf66fd5bc64b8a520, 0x4af300bbde9118b2
        .quad   0xef3c6d77a521b9f8, 0x5a8defe72e6dbf85
        .quad   0x4463da75efb25ffa, 0x53c3e7fcf3c902e0
        .quad   0x00000000000000dc, 0x33ad7f7fd9c4248f
        .quad   0xa9493190c62a5532, 0x4a3f82056a929f73
        .quad   0x3482530d0d3bd86a, 0xb62e7eb390dff3ea
        .quad   0xb13d0dd2caf9d989, 0x68073ee6c4d4f8f7
        .quad   0xe88fccd4fdbd992b, 0x0000000000000074

// 59 * G

        .quad   0x63be8a26eb16686b, 0xcba8524ec3472088
        .quad   0x1a90342d64373a8a, 0x055693c9b1344c69
        .quad   0xaae5c2934c222920, 0xc7223c5d98901999
        .quad   0x063c60342df29ead, 0xaeb454ad31876773
        .quad   0x0000000000000035, 0xcf4aa03c5381fa2e
        .quad   0xfd82c38cfaffe51a, 0xc9fd5fddd64ffec3
        .quad   0xb8cf8c44bc83d0b8, 0xe22f2ef3cb6efd45
        .quad   0x15a48db3660903f4, 0xdb0b0ca0aff1ba7f
        .quad   0x7ecbec147e7e43b4, 0x0000000000000018

// 61 * G

        .quad   0xcb53d8cfcfc376a1, 0x952bad1671543c41
        .quad   0xa5e7fce59a7b32d7, 0x7193c11a77dc0b39
        .quad   0x4cd724b1be8b1717, 0x8b6cd17d5b660d1a
        .quad   0x92ca7c732a1c7d8f, 0x544c4a011407425c
        .quad   0x0000000000000115, 0xb8eff8cd4a17604b
        .quad   0x56f22ee9c3fe5e24, 0xa834ff603afa032b
        .quad   0x03f78d54b7f553a8, 0xec097a3aed58c6a0
        .quad   0x79af485fef422cbf, 0x07996d2a399c872c
        .quad   0x3df9c6c0ac6485b3, 0x0000000000000115

// 63 * G

        .quad   0x0f5beb6fce8888e5, 0x75af7d025770ac8d
        .quad   0xc63996847586265e, 0x3ae99661308e125e
        .quad   0xe7f54fe4d51b0845, 0x1ca21b5affa0ddc1
        .quad   0xe82f799acb0a6e8e, 0x32753b64640c457f
        .quad   0x00000000000001c1, 0xe9d15ad2a03dba15
        .quad   0xaf657b5bf664a2ac, 0x13f78f82f0071283
        .quad   0x05d3dbdcec1896bc, 0x595e8c353aa22380
        .quad   0x1a9e093286414006, 0x6d81ac89b205d796
        .quad   0x47e184197a053817, 0x0000000000000153
