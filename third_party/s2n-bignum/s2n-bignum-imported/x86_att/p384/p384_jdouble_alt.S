// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point doubling on NIST curve P-384 in Jacobian coordinates
//
//    extern void p384_jdouble_alt(uint64_t p3[static 18],
//                                 const uint64_t p1[static 18]);
//
// Does p3 := 2 * p1 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
//
// Standard x86-64 ABI: RDI = p3, RSI = p1
// Microsoft x64 ABI:   RCX = p3, RDX = p1
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jdouble_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jdouble_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jdouble_alt)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48

// Pointer-offset pairs for inputs and outputs
// These assume %rdi = p3, %rsi = p1. The latter stays true
// but mul_p384 and sqr_p384 below modify %rdi. Thus, we need
// to save %rdi and restore it before the writes to outputs.

#define x_1 0(%rsi)
#define y_1 NUMSIZE(%rsi)
#define z_1 (2*NUMSIZE)(%rsi)

#define x_3 0(%rdi)
#define y_3 NUMSIZE(%rdi)
#define z_3 (2*NUMSIZE)(%rdi)

// Pointer-offset pairs for temporaries, with some aliasing
// NSPACE is the total stack needed for these temporaries

#define z2 (NUMSIZE*0)(%rsp)

#define t1b (NUMSIZE*1)(%rsp)
#define t2b (NUMSIZE*1)(%rsp)
#define t1c (NUMSIZE*1)(%rsp)

#define t1a (NUMSIZE*2)(%rsp)
#define x2p (NUMSIZE*2)(%rsp)
#define dx2 (NUMSIZE*2)(%rsp)

#define t2a (NUMSIZE*3)(%rsp)
#define xy2 (NUMSIZE*3)(%rsp)

#define y2 (NUMSIZE*4)(%rsp)

#define x4p (NUMSIZE*5)(%rsp)
#define d (NUMSIZE*5)(%rsp)

#define y4 (NUMSIZE*6)(%rsp)

// Temporaries for the actual input pointers

#define input_z (NUMSIZE*7)(%rsp)

// The macros mul_p384 and sqr_p384 below use a 48-byte scratch area at
// %rsp+344 for the low half of the product

#define NSPACE 392

// Corresponds to bignum_mul_p384_alt except for using %rdi in place of %rsi, without its initial "mov %rcx, %rdx",
// with the low half of the product stored at %rsp+344

#define mul_p384(P0,P1,P2)                      \
        movq   P1, %rax ;                        \
        mulq    P2;                  \
        movq   %rax, 344(%rsp) ;                   \
        movq   %rdx, %rbx ;                         \
        xorl   %ebp, %ebp ;                         \
        xorl   %r14d, %r14d ;                       \
        movq   P1, %rax ;                        \
        mulq    0x8+P2;              \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   %r14, %r14 ;                         \
        movq   0x8+P1, %rax ;                    \
        mulq    P2;                  \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   $0, %r14 ;                           \
        movq   %rbx, 352(%rsp) ;               \
        xorl   %ebx, %ebx ;                         \
        movq   P1, %rax ;                        \
        mulq    0x10+P2;             \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r14 ;                         \
        adcq   %rbx, %rbx ;                         \
        movq   0x8+P1, %rax ;                    \
        mulq    0x8+P2;              \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r14 ;                         \
        adcq   $0, %rbx ;                           \
        movq   0x10+P1, %rax ;                   \
        mulq    P2;                  \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r14 ;                         \
        adcq   $0, %rbx ;                           \
        movq   %rbp, 360(%rsp) ;              \
        xorl   %ebp, %ebp ;                         \
        movq   P1, %rax ;                        \
        mulq    0x18+P2;             \
        addq   %rax, %r14 ;                         \
        adcq   %rdx, %rbx ;                         \
        adcq   %rbp, %rbp ;                         \
        movq   0x8+P1, %rax ;                    \
        mulq    0x10+P2;             \
        addq   %rax, %r14 ;                         \
        adcq   %rdx, %rbx ;                         \
        adcq   $0, %rbp ;                           \
        movq   0x10+P1, %rax ;                   \
        mulq    0x8+P2;              \
        addq   %rax, %r14 ;                         \
        adcq   %rdx, %rbx ;                         \
        adcq   $0, %rbp ;                           \
        movq   0x18+P1, %rax ;                   \
        mulq    P2;                  \
        addq   %rax, %r14 ;                         \
        adcq   %rdx, %rbx ;                         \
        adcq   $0, %rbp ;                           \
        movq   %r14, 368(%rsp) ;              \
        xorl   %r8d, %r8d ;                         \
        movq   P1, %rax ;                        \
        mulq    0x20+P2;             \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   %r8, %r8 ;                           \
        movq   0x8+P1, %rax ;                    \
        mulq    0x18+P2;             \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   $0, %r8 ;                            \
        movq   0x10+P1, %rax ;                   \
        mulq    0x10+P2;             \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   $0, %r8 ;                            \
        movq   0x18+P1, %rax ;                   \
        mulq    0x8+P2;              \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   $0, %r8 ;                            \
        movq   0x20+P1, %rax ;                   \
        mulq    P2;                  \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   $0, %r8 ;                            \
        movq   %rbx, 376(%rsp) ;              \
        xorl   %r9d, %r9d ;                         \
        movq   P1, %rax ;                        \
        mulq    0x28+P2;             \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r8 ;                          \
        adcq   %r9, %r9 ;                           \
        movq   0x8+P1, %rax ;                    \
        mulq    0x20+P2;             \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r8 ;                          \
        adcq   $0, %r9 ;                            \
        movq   0x10+P1, %rax ;                   \
        mulq    0x18+P2;             \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r8 ;                          \
        adcq   $0, %r9 ;                            \
        movq   0x18+P1, %rax ;                   \
        mulq    0x10+P2;             \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r8 ;                          \
        adcq   $0, %r9 ;                            \
        movq   0x20+P1, %rax ;                   \
        mulq    0x8+P2;              \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r8 ;                          \
        adcq   $0, %r9 ;                            \
        movq   0x28+P1, %rax ;                   \
        mulq    P2;                  \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r8 ;                          \
        adcq   $0, %r9 ;                            \
        movq   %rbp, 384(%rsp) ;              \
        xorl   %r10d, %r10d ;                       \
        movq   0x8+P1, %rax ;                    \
        mulq    0x28+P2;             \
        addq   %rax, %r8 ;                          \
        adcq   %rdx, %r9 ;                          \
        adcq   %r10, %r10 ;                         \
        movq   0x10+P1, %rax ;                   \
        mulq    0x20+P2;             \
        addq   %rax, %r8 ;                          \
        adcq   %rdx, %r9 ;                          \
        adcq   $0, %r10 ;                           \
        movq   0x18+P1, %rax ;                   \
        mulq    0x18+P2;             \
        addq   %rax, %r8 ;                          \
        adcq   %rdx, %r9 ;                          \
        adcq   $0, %r10 ;                           \
        movq   0x20+P1, %rax ;                   \
        mulq    0x10+P2;             \
        addq   %rax, %r8 ;                          \
        adcq   %rdx, %r9 ;                          \
        adcq   $0, %r10 ;                           \
        movq   0x28+P1, %rax ;                   \
        mulq    0x8+P2;              \
        addq   %rax, %r8 ;                          \
        adcq   %rdx, %r9 ;                          \
        adcq   $0, %r10 ;                           \
        xorl   %r11d, %r11d ;                       \
        movq   0x10+P1, %rax ;                   \
        mulq    0x28+P2;             \
        addq   %rax, %r9 ;                          \
        adcq   %rdx, %r10 ;                         \
        adcq   %r11, %r11 ;                         \
        movq   0x18+P1, %rax ;                   \
        mulq    0x20+P2;             \
        addq   %rax, %r9 ;                          \
        adcq   %rdx, %r10 ;                         \
        adcq   $0, %r11 ;                           \
        movq   0x20+P1, %rax ;                   \
        mulq    0x18+P2;             \
        addq   %rax, %r9 ;                          \
        adcq   %rdx, %r10 ;                         \
        adcq   $0, %r11 ;                           \
        movq   0x28+P1, %rax ;                   \
        mulq    0x10+P2;             \
        addq   %rax, %r9 ;                          \
        adcq   %rdx, %r10 ;                         \
        adcq   $0, %r11 ;                           \
        xorl   %r12d, %r12d ;                       \
        movq   0x18+P1, %rax ;                   \
        mulq    0x28+P2;             \
        addq   %rax, %r10 ;                         \
        adcq   %rdx, %r11 ;                         \
        adcq   %r12, %r12 ;                         \
        movq   0x20+P1, %rax ;                   \
        mulq    0x20+P2;             \
        addq   %rax, %r10 ;                         \
        adcq   %rdx, %r11 ;                         \
        adcq   $0, %r12 ;                           \
        movq   0x28+P1, %rax ;                   \
        mulq    0x18+P2;             \
        addq   %rax, %r10 ;                         \
        adcq   %rdx, %r11 ;                         \
        adcq   $0, %r12 ;                           \
        xorl   %r13d, %r13d ;                       \
        movq   0x20+P1, %rax ;                   \
        mulq    0x28+P2;             \
        addq   %rax, %r11 ;                         \
        adcq   %rdx, %r12 ;                         \
        adcq   %r13, %r13 ;                         \
        movq   0x28+P1, %rax ;                   \
        mulq    0x20+P2;             \
        addq   %rax, %r11 ;                         \
        adcq   %rdx, %r12 ;                         \
        adcq   $0, %r13 ;                           \
        movq   0x28+P1, %rax ;                   \
        mulq    0x28+P2;             \
        addq   %rax, %r12 ;                         \
        adcq   %rdx, %r13 ;                         \
        movq   %r8, %rax ;                          \
        shlq   $32, %rax ;                          \
        movq   %r9, %rbx ;                          \
        shldq  $32, %r8, %rbx ;                       \
        movq   %r10, %rcx ;                         \
        shldq  $32, %r9, %rcx ;                       \
        movq   %r11, %rdx ;                         \
        shldq  $32, %r10, %rdx ;                      \
        movq   %r12, %rbp ;                         \
        shldq  $32, %r11, %rbp ;                      \
        movq   %r13, %rdi ;                         \
        shldq  $32, %r12, %rdi ;                      \
        movq   %r13, %r14 ;                         \
        shrq   $32, %r14 ;                          \
        xorl   %r15d, %r15d ;                       \
        subq   %rax, %r15 ;                         \
        sbbq   %rbx, %rax ;                         \
        sbbq   %rcx, %rbx ;                         \
        sbbq   %rdx, %rcx ;                         \
        sbbq   %rbp, %rdx ;                         \
        sbbq   %rdi, %rbp ;                         \
        sbbq   %r14, %rdi ;                         \
        sbbq   $0, %r14 ;                           \
        addq   344(%rsp), %r15 ;                   \
        adcq   352(%rsp), %rax ;               \
        adcq   360(%rsp), %rbx ;              \
        adcq   368(%rsp), %rcx ;              \
        adcq   376(%rsp), %rdx ;              \
        adcq   384(%rsp), %rbp ;              \
        adcq   $1, %rdi ;                           \
        adcq   $0, %r14 ;                           \
        addq   %r8, %r15 ;                          \
        adcq   %r9, %rax ;                          \
        adcq   %r10, %rbx ;                         \
        adcq   %r11, %rcx ;                         \
        adcq   %r12, %rdx ;                         \
        adcq   %r13, %rbp ;                         \
        adcq   $0, %rdi ;                           \
        adcq   $0, %r14 ;                           \
        addq   %r8, %rbx ;                          \
        adcq   %r9, %rcx ;                          \
        adcq   %r10, %rdx ;                         \
        adcq   %r11, %rbp ;                         \
        adcq   %r12, %rdi ;                         \
        adcq   %r13, %r14 ;                         \
        movl   $0, %r8d ;                           \
        adcq   %r8, %r8 ;                           \
        movq   %rdi, %r9 ;                          \
        shlq   $32, %r9 ;                           \
        movq   %r14, %r10 ;                         \
        shldq  $32, %rdi, %r10 ;                      \
        movq   %r8, %r11 ;                          \
        shldq  $32, %r14, %r11 ;                      \
        xorl   %r12d, %r12d ;                       \
        subq   %r9, %r12 ;                          \
        sbbq   %r10, %r9 ;                          \
        sbbq   %r11, %r10 ;                         \
        sbbq   $0, %r11 ;                           \
        addq   %rdi, %r12 ;                         \
        adcq   %r14, %r9 ;                          \
        adcq   %r8, %r10 ;                          \
        adcq   $0, %r11 ;                           \
        addq   %rdi, %r10 ;                         \
        adcq   %r14, %r11 ;                         \
        adcq   $0, %r8 ;                            \
        addq   %r12, %r15 ;                         \
        adcq   %r9, %rax ;                          \
        adcq   %r10, %rbx ;                         \
        adcq   %r11, %rcx ;                         \
        adcq   %r8, %rdx ;                          \
        adcq   $0, %rbp ;                           \
        movl   $0, %r13d ;                          \
        adcq   $-1, %r13 ;                          \
        movq   $0xffffffff00000001, %r9 ;           \
        andq   %r13, %r9 ;                          \
        movl   %r13d, %r10d ;                       \
        movq   %r13, %r11 ;                         \
        negq   %r11;                             \
        subq   %r9, %r15 ;                          \
        sbbq   %r10, %rax ;                         \
        sbbq   %r11, %rbx ;                         \
        sbbq   $0, %rcx ;                           \
        sbbq   $0, %rdx ;                           \
        sbbq   $0, %rbp ;                           \
        movq   %r15, P0 ;                        \
        movq   %rax, 0x8+P0 ;                    \
        movq   %rbx, 0x10+P0 ;                   \
        movq   %rcx, 0x18+P0 ;                   \
        movq   %rdx, 0x20+P0 ;                   \
        movq   %rbp, 0x28+P0

// Corresponds to bignum_sqr_p384_alt except for using %rdi in place of %rsi,
// with the low half of the product stored at %rsp+344

#define sqr_p384(P0,P1)                         \
        movq   P1, %rax ;                        \
        mulq   %rax;                             \
        movq   %rax, 344(%rsp) ;                   \
        movq   %rdx, %rbx ;                         \
        xorl   %ebp, %ebp ;                         \
        xorl   %r14d, %r14d ;                       \
        movq   P1, %rax ;                        \
        mulq    0x8+P1;              \
        addq   %rax, %rax ;                         \
        adcq   %rdx, %rdx ;                         \
        adcq   $0, %r14 ;                           \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   $0, %r14 ;                           \
        movq   %rbx, 352(%rsp) ;               \
        xorl   %ebx, %ebx ;                         \
        movq   0x8+P1, %rax ;                    \
        mulq   %rax;                             \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r14 ;                         \
        adcq   $0, %rbx ;                           \
        movq   P1, %rax ;                        \
        mulq    0x10+P1;             \
        addq   %rax, %rax ;                         \
        adcq   %rdx, %rdx ;                         \
        adcq   $0, %rbx ;                           \
        addq   %rax, %rbp ;                         \
        adcq   %rdx, %r14 ;                         \
        adcq   $0, %rbx ;                           \
        movq   %rbp, 360(%rsp) ;              \
        movq   P1, %rax ;                        \
        mulq    0x18+P1;             \
        xorl   %ebp, %ebp ;                         \
        movq   %rax, %rcx ;                         \
        movq   %rdx, %r15 ;                         \
        movq   0x8+P1, %rax ;                    \
        mulq    0x10+P1;             \
        addq   %rax, %rcx ;                         \
        adcq   %rdx, %r15 ;                         \
        adcq   $0, %rbp ;                           \
        addq   %rcx, %rcx ;                         \
        adcq   %r15, %r15 ;                         \
        adcq   %rbp, %rbp ;                         \
        addq   %rcx, %r14 ;                         \
        adcq   %r15, %rbx ;                         \
        adcq   $0, %rbp ;                           \
        movq   %r14, 368(%rsp) ;              \
        movq   P1, %rax ;                        \
        mulq    0x20+P1;             \
        xorl   %r8d, %r8d ;                         \
        movq   %rax, %rcx ;                         \
        movq   %rdx, %r15 ;                         \
        movq   0x8+P1, %rax ;                    \
        mulq    0x18+P1;             \
        addq   %rax, %rcx ;                         \
        adcq   %rdx, %r15 ;                         \
        adcq   $0, %r8 ;                            \
        addq   %rcx, %rcx ;                         \
        adcq   %r15, %r15 ;                         \
        adcq   %r8, %r8 ;                           \
        addq   %rcx, %rbx ;                         \
        adcq   %r15, %rbp ;                         \
        adcq   $0, %r8 ;                            \
        movq   0x10+P1, %rax ;                   \
        mulq   %rax;                             \
        addq   %rax, %rbx ;                         \
        adcq   %rdx, %rbp ;                         \
        adcq   $0, %r8 ;                            \
        movq   %rbx, 376(%rsp) ;              \
        movq   P1, %rax ;                        \
        mulq    0x28+P1;             \
        xorl   %r9d, %r9d ;                         \
        movq   %rax, %rcx ;                         \
        movq   %rdx, %r15 ;                         \
        movq   0x8+P1, %rax ;                    \
        mulq    0x20+P1;             \
        addq   %rax, %rcx ;                         \
        adcq   %rdx, %r15 ;                         \
        adcq   $0, %r9 ;                            \
        movq   0x10+P1, %rax ;                   \
        mulq    0x18+P1;             \
        addq   %rax, %rcx ;                         \
        adcq   %rdx, %r15 ;                         \
        adcq   $0, %r9 ;                            \
        addq   %rcx, %rcx ;                         \
        adcq   %r15, %r15 ;                         \
        adcq   %r9, %r9 ;                           \
        addq   %rcx, %rbp ;                         \
        adcq   %r15, %r8 ;                          \
        adcq   $0, %r9 ;                            \
        movq   %rbp, 384(%rsp) ;              \
        movq   0x8+P1, %rax ;                    \
        mulq    0x28+P1;             \
        xorl   %r10d, %r10d ;                       \
        movq   %rax, %rcx ;                         \
        movq   %rdx, %r15 ;                         \
        movq   0x10+P1, %rax ;                   \
        mulq    0x20+P1;             \
        addq   %rax, %rcx ;                         \
        adcq   %rdx, %r15 ;                         \
        adcq   $0, %r10 ;                           \
        addq   %rcx, %rcx ;                         \
        adcq   %r15, %r15 ;                         \
        adcq   %r10, %r10 ;                         \
        addq   %rcx, %r8 ;                          \
        adcq   %r15, %r9 ;                          \
        adcq   $0, %r10 ;                           \
        movq   0x18+P1, %rax ;                   \
        mulq   %rax;                             \
        addq   %rax, %r8 ;                          \
        adcq   %rdx, %r9 ;                          \
        adcq   $0, %r10 ;                           \
        movq   0x10+P1, %rax ;                   \
        mulq    0x28+P1;             \
        xorl   %r11d, %r11d ;                       \
        movq   %rax, %rcx ;                         \
        movq   %rdx, %r15 ;                         \
        movq   0x18+P1, %rax ;                   \
        mulq    0x20+P1;             \
        addq   %rax, %rcx ;                         \
        adcq   %rdx, %r15 ;                         \
        adcq   $0, %r11 ;                           \
        addq   %rcx, %rcx ;                         \
        adcq   %r15, %r15 ;                         \
        adcq   %r11, %r11 ;                         \
        addq   %rcx, %r9 ;                          \
        adcq   %r15, %r10 ;                         \
        adcq   $0, %r11 ;                           \
        xorl   %r12d, %r12d ;                       \
        movq   0x18+P1, %rax ;                   \
        mulq    0x28+P1;             \
        addq   %rax, %rax ;                         \
        adcq   %rdx, %rdx ;                         \
        adcq   $0, %r12 ;                           \
        addq   %rax, %r10 ;                         \
        adcq   %rdx, %r11 ;                         \
        adcq   $0, %r12 ;                           \
        movq   0x20+P1, %rax ;                   \
        mulq   %rax;                             \
        addq   %rax, %r10 ;                         \
        adcq   %rdx, %r11 ;                         \
        adcq   $0, %r12 ;                           \
        xorl   %r13d, %r13d ;                       \
        movq   0x20+P1, %rax ;                   \
        mulq    0x28+P1;             \
        addq   %rax, %rax ;                         \
        adcq   %rdx, %rdx ;                         \
        adcq   $0, %r13 ;                           \
        addq   %rax, %r11 ;                         \
        adcq   %rdx, %r12 ;                         \
        adcq   $0, %r13 ;                           \
        movq   0x28+P1, %rax ;                   \
        mulq   %rax;                             \
        addq   %rax, %r12 ;                         \
        adcq   %rdx, %r13 ;                         \
        movq   %r8, %rax ;                          \
        shlq   $32, %rax ;                          \
        movq   %r9, %rbx ;                          \
        shldq  $32, %r8, %rbx ;                       \
        movq   %r10, %rcx ;                         \
        shldq  $32, %r9, %rcx ;                       \
        movq   %r11, %rdx ;                         \
        shldq  $32, %r10, %rdx ;                      \
        movq   %r12, %rbp ;                         \
        shldq  $32, %r11, %rbp ;                      \
        movq   %r13, %rdi ;                         \
        shldq  $32, %r12, %rdi ;                      \
        movq   %r13, %r14 ;                         \
        shrq   $32, %r14 ;                          \
        xorl   %r15d, %r15d ;                       \
        subq   %rax, %r15 ;                         \
        sbbq   %rbx, %rax ;                         \
        sbbq   %rcx, %rbx ;                         \
        sbbq   %rdx, %rcx ;                         \
        sbbq   %rbp, %rdx ;                         \
        sbbq   %rdi, %rbp ;                         \
        sbbq   %r14, %rdi ;                         \
        sbbq   $0, %r14 ;                           \
        addq   344(%rsp), %r15 ;                   \
        adcq   352(%rsp), %rax ;               \
        adcq   360(%rsp), %rbx ;              \
        adcq   368(%rsp), %rcx ;              \
        adcq   376(%rsp), %rdx ;              \
        adcq   384(%rsp), %rbp ;              \
        adcq   $1, %rdi ;                           \
        adcq   $0, %r14 ;                           \
        addq   %r8, %r15 ;                          \
        adcq   %r9, %rax ;                          \
        adcq   %r10, %rbx ;                         \
        adcq   %r11, %rcx ;                         \
        adcq   %r12, %rdx ;                         \
        adcq   %r13, %rbp ;                         \
        adcq   $0, %rdi ;                           \
        adcq   $0, %r14 ;                           \
        addq   %r8, %rbx ;                          \
        adcq   %r9, %rcx ;                          \
        adcq   %r10, %rdx ;                         \
        adcq   %r11, %rbp ;                         \
        adcq   %r12, %rdi ;                         \
        adcq   %r13, %r14 ;                         \
        movl   $0, %r8d ;                           \
        adcq   %r8, %r8 ;                           \
        movq   %rdi, %r9 ;                          \
        shlq   $32, %r9 ;                           \
        movq   %r14, %r10 ;                         \
        shldq  $32, %rdi, %r10 ;                      \
        movq   %r8, %r11 ;                          \
        shldq  $32, %r14, %r11 ;                      \
        xorl   %r12d, %r12d ;                       \
        subq   %r9, %r12 ;                          \
        sbbq   %r10, %r9 ;                          \
        sbbq   %r11, %r10 ;                         \
        sbbq   $0, %r11 ;                           \
        addq   %rdi, %r12 ;                         \
        adcq   %r14, %r9 ;                          \
        adcq   %r8, %r10 ;                          \
        adcq   $0, %r11 ;                           \
        addq   %rdi, %r10 ;                         \
        adcq   %r14, %r11 ;                         \
        adcq   $0, %r8 ;                            \
        addq   %r12, %r15 ;                         \
        adcq   %r9, %rax ;                          \
        adcq   %r10, %rbx ;                         \
        adcq   %r11, %rcx ;                         \
        adcq   %r8, %rdx ;                          \
        adcq   $0, %rbp ;                           \
        movl   $0, %r13d ;                          \
        adcq   $-1, %r13 ;                          \
        movq   $0xffffffff00000001, %r9 ;           \
        andq   %r13, %r9 ;                          \
        movl   %r13d, %r10d ;                       \
        movq   %r13, %r11 ;                         \
        negq   %r11;                             \
        subq   %r9, %r15 ;                          \
        sbbq   %r10, %rax ;                         \
        sbbq   %r11, %rbx ;                         \
        sbbq   $0, %rcx ;                           \
        sbbq   $0, %rdx ;                           \
        sbbq   $0, %rbp ;                           \
        movq   %r15, P0 ;                        \
        movq   %rax, 0x8+P0 ;                    \
        movq   %rbx, 0x10+P0 ;                   \
        movq   %rcx, 0x18+P0 ;                   \
        movq   %rdx, 0x20+P0 ;                   \
        movq   %rbp, 0x28+P0

#define sub_p384(P0,P1,P2)                      \
        movq   P1, %rax ;                        \
        subq   P2, %rax ;                        \
        movq   0x8+P1, %rdx ;                    \
        sbbq   0x8+P2, %rdx ;                    \
        movq   0x10+P1, %r8 ;                    \
        sbbq   0x10+P2, %r8 ;                    \
        movq   0x18+P1, %r9 ;                    \
        sbbq   0x18+P2, %r9 ;                    \
        movq   0x20+P1, %r10 ;                   \
        sbbq   0x20+P2, %r10 ;                   \
        movq   0x28+P1, %r11 ;                   \
        sbbq   0x28+P2, %r11 ;                   \
        sbbq   %rcx, %rcx ;                         \
        movl   $0xffffffff, %ebx ;                  \
        andq   %rbx, %rcx ;                         \
        xorq   %rbx, %rbx ;                         \
        subq   %rcx, %rbx ;                         \
        subq   %rbx, %rax ;                         \
        movq   %rax, P0 ;                        \
        sbbq   %rcx, %rdx ;                         \
        movq   %rdx, 0x8+P0 ;                    \
        sbbq   %rax, %rax ;                         \
        andq   %rbx, %rcx ;                         \
        negq   %rax;                             \
        sbbq   %rcx, %r8 ;                          \
        movq   %r8, 0x10+P0 ;                    \
        sbbq   $0x0, %r9 ;                          \
        movq   %r9, 0x18+P0 ;                    \
        sbbq   $0x0, %r10 ;                         \
        movq   %r10, 0x20+P0 ;                   \
        sbbq   $0x0, %r11 ;                         \
        movq   %r11, 0x28+P0

// Simplified bignum_add_p384, without carry chain suspension

#define add_p384(P0,P1,P2)                      \
        movq   P1, %rax ;                        \
        addq   P2, %rax ;                        \
        movq   0x8+P1, %rcx ;                    \
        adcq   0x8+P2, %rcx ;                    \
        movq   0x10+P1, %r8 ;                    \
        adcq   0x10+P2, %r8 ;                    \
        movq   0x18+P1, %r9 ;                    \
        adcq   0x18+P2, %r9 ;                    \
        movq   0x20+P1, %r10 ;                   \
        adcq   0x20+P2, %r10 ;                   \
        movq   0x28+P1, %r11 ;                   \
        adcq   0x28+P2, %r11 ;                   \
        movl   $0x0, %edx ;                         \
        adcq   %rdx, %rdx ;                         \
        movq   $0xffffffff00000001, %rbp ;          \
        addq   %rbp, %rax ;                         \
        movl   $0xffffffff, %ebp ;                  \
        adcq   %rbp, %rcx ;                         \
        adcq   $0x1, %r8 ;                          \
        adcq   $0x0, %r9 ;                          \
        adcq   $0x0, %r10 ;                         \
        adcq   $0x0, %r11 ;                         \
        adcq   $0xffffffffffffffff, %rdx ;          \
        movl   $1, %ebx ;                           \
        andq   %rdx, %rbx ;                         \
        andq   %rbp, %rdx ;                         \
        xorq   %rbp, %rbp ;                         \
        subq   %rdx, %rbp ;                         \
        subq   %rbp, %rax ;                         \
        movq   %rax, P0 ;                        \
        sbbq   %rdx, %rcx ;                         \
        movq   %rcx, 0x8+P0 ;                    \
        sbbq   %rbx, %r8 ;                          \
        movq   %r8, 0x10+P0 ;                    \
        sbbq   $0x0, %r9 ;                          \
        movq   %r9, 0x18+P0 ;                    \
        sbbq   $0x0, %r10 ;                         \
        movq   %r10, 0x20+P0 ;                   \
        sbbq   $0x0, %r11 ;                         \
        movq   %r11, 0x28+P0

// P0 = 4 * P1 - P2

#define cmsub41_p384(P0,P1,P2)                  \
        movq    40+P1, %rcx ;                   \
        movq    %rcx, %r13 ;                       \
        shrq    $62, %rcx ;                        \
        movq    32+P1, %r12 ;                   \
        shldq   $2, %r12, %r13 ;                    \
        movq    24+P1, %r11 ;                   \
        shldq   $2, %r11, %r12 ;                    \
        movq    16+P1, %r10 ;                   \
        shldq   $2, %r10, %r11 ;                    \
        movq    8+P1, %r9 ;                     \
        shldq   $2, %r9, %r10 ;                     \
        movq    P1, %r8 ;                       \
        shldq   $2, %r8, %r9 ;                      \
        shlq    $2, %r8 ;                          \
        addq    $1, %rcx ;                         \
        subq    P2, %r8 ;                       \
        sbbq    0x8+P2, %r9 ;                   \
        sbbq    0x10+P2, %r10 ;                 \
        sbbq    0x18+P2, %r11 ;                 \
        sbbq    0x20+P2, %r12 ;                 \
        sbbq    0x28+P2, %r13 ;                 \
        sbbq    $0, %rcx ;                          \
        movq    $0xffffffff00000001, %rax ;         \
        mulq    %rcx;                            \
        addq    %rax, %r8 ;                         \
        adcq    %rdx, %r9 ;                         \
        adcq    %rcx, %r10 ;                        \
        movq    %rcx, %rax ;                        \
        sbbq    %rcx, %rcx ;                        \
        movl    $0xffffffff, %edx ;                 \
        negq    %rcx;                            \
        mulq    %rdx;                            \
        addq    %rax, %r9 ;                         \
        adcq    %rdx, %r10 ;                        \
        adcq    %rcx, %r11 ;                        \
        adcq    $0x0, %r12 ;                        \
        adcq    $0x0, %r13 ;                        \
        sbbq    %rcx, %rcx ;                        \
        notq    %rcx;                            \
        movl    $0xffffffff, %edx ;                 \
        xorq    %rax, %rax ;                        \
        andq    %rcx, %rdx ;                        \
        subq    %rdx, %rax ;                        \
        andq    $0x1, %rcx ;                        \
        subq    %rax, %r8 ;                         \
        movq    %r8, P0 ;                        \
        sbbq    %rdx, %r9 ;                         \
        movq    %r9, 0x8+P0 ;                    \
        sbbq    %rcx, %r10 ;                        \
        movq    %r10, 0x10+P0 ;                  \
        sbbq    $0x0, %r11 ;                        \
        movq    %r11, 0x18+P0 ;                  \
        sbbq    $0x0, %r12 ;                        \
        movq    %r12, 0x20+P0 ;                  \
        sbbq    $0x0, %r13 ;                        \
        movq    %r13, 0x28+P0

// P0 = C * P1 - D * P2

#define cmsub_p384(P0,C,P1,D,P2)                \
        movq    $0x00000000ffffffff, %r9 ;         \
        subq    P2, %r9 ;                       \
        movq    $0xffffffff00000000, %r10 ;         \
        sbbq    8+P2, %r10 ;                     \
        movq    $0xfffffffffffffffe, %r11 ;        \
        sbbq    16+P2, %r11 ;                   \
        movq    $0xffffffffffffffff, %r12 ;        \
        sbbq    24+P2, %r12 ;                   \
        movq    $0xffffffffffffffff, %r13 ;        \
        sbbq    32+P2, %r13 ;                   \
        movq    $0xffffffffffffffff, %r14 ;        \
        sbbq    40+P2, %r14 ;                   \
        movq    $D, %rcx ;                         \
        movq    %r9, %rax ;                        \
        mulq    %rcx;                            \
        movq    %rax, %r8 ;                        \
        movq    %rdx, %r9 ;                        \
        movq    %r10, %rax ;                       \
        xorl    %r10d, %r10d ;                     \
        mulq    %rcx;                            \
        addq    %rax, %r9 ;                        \
        adcq    %rdx, %r10 ;                       \
        movq    %r11, %rax ;                       \
        xorl    %r11d, %r11d ;                     \
        mulq    %rcx;                            \
        addq    %rax, %r10 ;                       \
        adcq    %rdx, %r11 ;                       \
        movq    %r12, %rax ;                       \
        xorl    %r12d, %r12d ;                     \
        mulq    %rcx;                            \
        addq    %rax, %r11 ;                       \
        adcq    %rdx, %r12 ;                       \
        movq    %r13, %rax ;                       \
        xorl    %r13d, %r13d ;                     \
        mulq    %rcx;                            \
        addq    %rax, %r12 ;                       \
        adcq    %rdx, %r13 ;                       \
        movq    %r14, %rax ;                       \
        movl    $1, %r14d ;                        \
        mulq    %rcx;                            \
        addq    %rax, %r13 ;                       \
        adcq    %rdx, %r14 ;                       \
        movl    $C, %ecx ;                         \
        movq    P1, %rax ;                      \
        mulq    %rcx;                            \
        addq    %rax, %r8 ;                        \
        adcq    %rdx, %r9 ;                        \
        sbbq    %rbx, %rbx ;                       \
        movq    0x8+P1, %rax ;                  \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r9 ;                        \
        adcq    %rdx, %r10 ;                       \
        sbbq    %rbx, %rbx ;                       \
        movq    0x10+P1, %rax ;                 \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r10 ;                       \
        adcq    %rdx, %r11 ;                       \
        sbbq    %rbx, %rbx ;                       \
        movq    0x18+P1, %rax ;                 \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r11 ;                       \
        adcq    %rdx, %r12 ;                       \
        sbbq    %rbx, %rbx ;                       \
        movq    0x20+P1, %rax ;                 \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r12 ;                       \
        adcq    %rdx, %r13 ;                       \
        sbbq    %rbx, %rbx ;                       \
        movq    0x28+P1, %rax ;                 \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r13 ;                       \
        adcq    %rdx, %r14 ;                       \
        movq    $0xffffffff00000001, %rax ;         \
        mulq    %r14;                            \
        addq    %rax, %r8 ;                         \
        adcq    %rdx, %r9 ;                         \
        adcq    %r14, %r10 ;                        \
        movq    %r14, %rax ;                        \
        sbbq    %rcx, %rcx ;                        \
        movl    $0xffffffff, %edx ;                 \
        negq    %rcx;                            \
        mulq    %rdx;                            \
        addq    %rax, %r9 ;                         \
        adcq    %rdx, %r10 ;                        \
        adcq    %rcx, %r11 ;                        \
        adcq    $0x0, %r12 ;                        \
        adcq    $0x0, %r13 ;                        \
        sbbq    %rcx, %rcx ;                        \
        notq    %rcx;                            \
        movl    $0xffffffff, %edx ;                 \
        xorq    %rax, %rax ;                        \
        andq    %rcx, %rdx ;                        \
        subq    %rdx, %rax ;                        \
        andq    $0x1, %rcx ;                        \
        subq    %rax, %r8 ;                         \
        movq    %r8, P0 ;                        \
        sbbq    %rdx, %r9 ;                         \
        movq    %r9, 0x8+P0 ;                    \
        sbbq    %rcx, %r10 ;                        \
        movq    %r10, 0x10+P0 ;                  \
        sbbq    $0x0, %r11 ;                        \
        movq    %r11, 0x18+P0 ;                  \
        sbbq    $0x0, %r12 ;                        \
        movq    %r12, 0x20+P0 ;                  \
        sbbq    $0x0, %r13 ;                        \
        movq    %r13, 0x28+P0

// A weak version of add that only guarantees sum in 6 digits

#define weakadd_p384(P0,P1,P2)                  \
        movq   P1, %rax ;                        \
        addq   P2, %rax ;                        \
        movq   0x8+P1, %rcx ;                    \
        adcq   0x8+P2, %rcx ;                    \
        movq   0x10+P1, %r8 ;                    \
        adcq   0x10+P2, %r8 ;                    \
        movq   0x18+P1, %r9 ;                    \
        adcq   0x18+P2, %r9 ;                    \
        movq   0x20+P1, %r10 ;                   \
        adcq   0x20+P2, %r10 ;                   \
        movq   0x28+P1, %r11 ;                   \
        adcq   0x28+P2, %r11 ;                   \
        sbbq   %rdx, %rdx ;                         \
        movl   $1, %ebx ;                           \
        andq   %rdx, %rbx ;                         \
        movl   $0xffffffff, %ebp ;                  \
        andq   %rbp, %rdx ;                         \
        xorq   %rbp, %rbp ;                         \
        subq   %rdx, %rbp ;                         \
        addq   %rbp, %rax ;                         \
        movq   %rax, P0 ;                        \
        adcq   %rdx, %rcx ;                         \
        movq   %rcx, 0x8+P0 ;                    \
        adcq   %rbx, %r8 ;                          \
        movq   %r8, 0x10+P0 ;                    \
        adcq   $0x0, %r9 ;                          \
        movq   %r9, 0x18+P0 ;                    \
        adcq   $0x0, %r10 ;                         \
        movq   %r10, 0x20+P0 ;                   \
        adcq   $0x0, %r11 ;                         \
        movq   %r11, 0x28+P0

// P0 = 3 * P1 - 8 * P2

#define cmsub38_p384(P0,P1,P2)                  \
        movq    $0x00000000ffffffff, %r8 ;         \
        subq    P2, %r8 ;                       \
        movq    $0xffffffff00000000, %r9 ;         \
        sbbq    8+P2, %r9 ;                     \
        movq    $0xfffffffffffffffe, %r10 ;        \
        sbbq    16+P2, %r10 ;                   \
        movq    $0xffffffffffffffff, %r11 ;        \
        sbbq    24+P2, %r11 ;                   \
        movq    $0xffffffffffffffff, %r12 ;        \
        sbbq    32+P2, %r12 ;                   \
        movq    $0xffffffffffffffff, %r13 ;        \
        sbbq    40+P2, %r13 ;                   \
        movq    %r13, %r14 ;                       \
        shrq    $61, %r14 ;                        \
        shldq   $3, %r12, %r13 ;                    \
        shldq   $3, %r11, %r12 ;                    \
        shldq   $3, %r10, %r11 ;                    \
        shldq   $3, %r9, %r10 ;                     \
        shldq   $3, %r8, %r9 ;                      \
        shlq    $3, %r8 ;                          \
        addq    $1, %r14 ;                         \
        movl    $3, %ecx ;                         \
        movq    P1, %rax ;                      \
        mulq    %rcx;                            \
        addq    %rax, %r8 ;                        \
        adcq    %rdx, %r9 ;                        \
        sbbq    %rbx, %rbx ;                       \
        movq    0x8+P1, %rax ;                  \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r9 ;                        \
        adcq    %rdx, %r10 ;                       \
        sbbq    %rbx, %rbx ;                       \
        movq    0x10+P1, %rax ;                 \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r10 ;                       \
        adcq    %rdx, %r11 ;                       \
        sbbq    %rbx, %rbx ;                       \
        movq    0x18+P1, %rax ;                 \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r11 ;                       \
        adcq    %rdx, %r12 ;                       \
        sbbq    %rbx, %rbx ;                       \
        movq    0x20+P1, %rax ;                 \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r12 ;                       \
        adcq    %rdx, %r13 ;                       \
        sbbq    %rbx, %rbx ;                       \
        movq    0x28+P1, %rax ;                 \
        mulq    %rcx;                            \
        subq    %rbx, %rdx ;                       \
        addq    %rax, %r13 ;                       \
        adcq    %rdx, %r14 ;                       \
        movq    $0xffffffff00000001, %rax ;         \
        mulq    %r14;                            \
        addq    %rax, %r8 ;                         \
        adcq    %rdx, %r9 ;                         \
        adcq    %r14, %r10 ;                        \
        movq    %r14, %rax ;                        \
        sbbq    %rcx, %rcx ;                        \
        movl    $0xffffffff, %edx ;                 \
        negq    %rcx;                            \
        mulq    %rdx;                            \
        addq    %rax, %r9 ;                         \
        adcq    %rdx, %r10 ;                        \
        adcq    %rcx, %r11 ;                        \
        adcq    $0x0, %r12 ;                        \
        adcq    $0x0, %r13 ;                        \
        sbbq    %rcx, %rcx ;                        \
        notq    %rcx;                            \
        movl    $0xffffffff, %edx ;                 \
        xorq    %rax, %rax ;                        \
        andq    %rcx, %rdx ;                        \
        subq    %rdx, %rax ;                        \
        andq    $0x1, %rcx ;                        \
        subq    %rax, %r8 ;                         \
        movq    %r8, P0 ;                        \
        sbbq    %rdx, %r9 ;                         \
        movq    %r9, 0x8+P0 ;                    \
        sbbq    %rcx, %r10 ;                        \
        movq    %r10, 0x10+P0 ;                  \
        sbbq    $0x0, %r11 ;                        \
        movq    %r11, 0x18+P0 ;                  \
        sbbq    $0x0, %r12 ;                        \
        movq    %r12, 0x20+P0 ;                  \
        sbbq    $0x0, %r13 ;                        \
        movq    %r13, 0x28+P0

S2N_BN_SYMBOL(p384_jdouble_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Save registers and make room on stack for temporary variables
// Save the output pointer %rdi which gets overwritten in earlier
// operations before it is used.

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)

        CFI_DEC_RSP(NSPACE)

        movq    %rdi, input_z

// Main code, just a sequence of basic field operations

// z2 = z^2

        sqr_p384(z2,z_1)

// t1b = y + z

        add_p384(t1b,y_1,z_1)

// t1a = x + z^2

        weakadd_p384(t1a,x_1,z2)

// t2a = x - z^2

        sub_p384(t2a,x_1,z2)

// y2 = y^2

        sqr_p384(y2,y_1)

// x2p = x^2 - z^4 = (x + z^2) * (x - z^2)

        mul_p384(x2p,t1a,t2a)

// xy2 = x * y^2

        mul_p384(xy2,x_1,y2)

// x4p = x2p^2

        sqr_p384(x4p,x2p)

// t2b = (y + z)^2

        sqr_p384(t2b,t1b)

// d = 12 * xy2 - 9 * x4p

        cmsub_p384(d,12,xy2,9,x4p)

// t1c = y^2 + 2 * y * z

        sub_p384(t1c,t2b,z2)

// y4 = y^4

        sqr_p384(y4,y2)

// dx2 = d * x2p

        mul_p384(dx2,d,x2p)

// z_3' = 2 * y * z

        movq    input_z, %rdi
        sub_p384(z_3,t1c,y2)

// x' = 4 * xy2 - d

        cmsub41_p384(x_3,xy2,d)

// y' = 3 * dx2 - 8 * y4

        cmsub38_p384(y_3,dx2,y4)

// Restore stack and registers

        CFI_INC_RSP(NSPACE)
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

S2N_BN_SIZE_DIRECTIVE(p384_jdouble_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
