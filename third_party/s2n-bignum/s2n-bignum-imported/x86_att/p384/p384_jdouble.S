// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point doubling on NIST curve P-384 in Jacobian coordinates
//
//    extern void p384_jdouble(uint64_t p3[static 18],
//                             const uint64_t p1[static 18]);
//
// Does p3 := 2 * p1 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
//
// Standard x86-64 ABI: RDI = p3, RSI = p1
// Microsoft x64 ABI:   RCX = p3, RDX = p1
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jdouble)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jdouble)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jdouble)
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

#define t1b (NUMSIZE*0)(%rsp)
#define t2b (NUMSIZE*0)(%rsp)
#define t1c (NUMSIZE*0)(%rsp)

#define z2 (NUMSIZE*1)(%rsp)
#define y4 (NUMSIZE*1)(%rsp)

#define t1a (NUMSIZE*2)(%rsp)
#define x2p (NUMSIZE*2)(%rsp)
#define dx2 (NUMSIZE*2)(%rsp)

#define t2a (NUMSIZE*3)(%rsp)
#define xy2 (NUMSIZE*3)(%rsp)

#define y2 (NUMSIZE*4)(%rsp)

#define x4p (NUMSIZE*5)(%rsp)
#define d (NUMSIZE*5)(%rsp)

// Temporaries for the actual input pointers

#define input_z (NUMSIZE*6)(%rsp)

// The macros mul_p384 and sqr_p384 below use a 48-byte scratch area at
// %rsp+296 for the low half of the product

#define NSPACE 344

// Corresponds to bignum_mul_p384 except for using %rdi in place of %rsi, without its initial "mov %rcx, %rdx",
// with the low half of the product stored at %rsp+296

#define mul_p384(P0,P1,P2)                      \
        movq   P2, %rdx ;                        \
        xorl   %ebp, %ebp ;                         \
        mulxq  P1, %r8, %r9 ;                      \
        movq   %r8, 296(%rsp) ;                    \
        mulxq  0x8+P1, %rbx, %r10 ;                \
        adcxq  %rbx, %r9 ;                          \
        mulxq  0x10+P1, %rbx, %r11 ;               \
        adcxq  %rbx, %r10 ;                         \
        mulxq  0x18+P1, %rbx, %r12 ;               \
        adcxq  %rbx, %r11 ;                         \
        mulxq  0x20+P1, %rbx, %r13 ;               \
        adcxq  %rbx, %r12 ;                         \
        mulxq  0x28+P1, %rbx, %r8 ;                \
        adcxq  %rbx, %r13 ;                         \
        adcxq  %rbp, %r8 ;                          \
        movq   0x8+P2, %rdx ;                    \
        xorl   %ebp, %ebp ;                         \
        mulxq  P1, %rax, %rbx ;                    \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rbx, %r10 ;                         \
        movq   %r9, 304(%rsp) ;                \
        mulxq  0x8+P1, %rax, %rbx ;                \
        adcxq  %rax, %r10 ;                         \
        adoxq  %rbx, %r11 ;                         \
        mulxq  0x10+P1, %rax, %rbx ;               \
        adcxq  %rax, %r11 ;                         \
        adoxq  %rbx, %r12 ;                         \
        mulxq  0x18+P1, %rax, %rbx ;               \
        adcxq  %rax, %r12 ;                         \
        adoxq  %rbx, %r13 ;                         \
        mulxq  0x20+P1, %rax, %rbx ;               \
        adcxq  %rax, %r13 ;                         \
        adoxq  %rbx, %r8 ;                          \
        mulxq  0x28+P1, %rax, %r9 ;                \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rbp, %r9 ;                          \
        adcxq  %rbp, %r9 ;                          \
        movq   0x10+P2, %rdx ;                   \
        xorl   %ebp, %ebp ;                         \
        mulxq  P1, %rax, %rbx ;                    \
        adcxq  %rax, %r10 ;                         \
        adoxq  %rbx, %r11 ;                         \
        movq   %r10, 312(%rsp) ;              \
        mulxq  0x8+P1, %rax, %rbx ;                \
        adcxq  %rax, %r11 ;                         \
        adoxq  %rbx, %r12 ;                         \
        mulxq  0x10+P1, %rax, %rbx ;               \
        adcxq  %rax, %r12 ;                         \
        adoxq  %rbx, %r13 ;                         \
        mulxq  0x18+P1, %rax, %rbx ;               \
        adcxq  %rax, %r13 ;                         \
        adoxq  %rbx, %r8 ;                          \
        mulxq  0x20+P1, %rax, %rbx ;               \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rbx, %r9 ;                          \
        mulxq  0x28+P1, %rax, %r10 ;               \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rbp, %r10 ;                         \
        adcxq  %rbp, %r10 ;                         \
        movq   0x18+P2, %rdx ;                   \
        xorl   %ebp, %ebp ;                         \
        mulxq  P1, %rax, %rbx ;                    \
        adcxq  %rax, %r11 ;                         \
        adoxq  %rbx, %r12 ;                         \
        movq   %r11, 320(%rsp) ;              \
        mulxq  0x8+P1, %rax, %rbx ;                \
        adcxq  %rax, %r12 ;                         \
        adoxq  %rbx, %r13 ;                         \
        mulxq  0x10+P1, %rax, %rbx ;               \
        adcxq  %rax, %r13 ;                         \
        adoxq  %rbx, %r8 ;                          \
        mulxq  0x18+P1, %rax, %rbx ;               \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rbx, %r9 ;                          \
        mulxq  0x20+P1, %rax, %rbx ;               \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rbx, %r10 ;                         \
        mulxq  0x28+P1, %rax, %r11 ;               \
        adcxq  %rax, %r10 ;                         \
        adoxq  %rbp, %r11 ;                         \
        adcxq  %rbp, %r11 ;                         \
        movq   0x20+P2, %rdx ;                   \
        xorl   %ebp, %ebp ;                         \
        mulxq  P1, %rax, %rbx ;                    \
        adcxq  %rax, %r12 ;                         \
        adoxq  %rbx, %r13 ;                         \
        movq   %r12, 328(%rsp) ;              \
        mulxq  0x8+P1, %rax, %rbx ;                \
        adcxq  %rax, %r13 ;                         \
        adoxq  %rbx, %r8 ;                          \
        mulxq  0x10+P1, %rax, %rbx ;               \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rbx, %r9 ;                          \
        mulxq  0x18+P1, %rax, %rbx ;               \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rbx, %r10 ;                         \
        mulxq  0x20+P1, %rax, %rbx ;               \
        adcxq  %rax, %r10 ;                         \
        adoxq  %rbx, %r11 ;                         \
        mulxq  0x28+P1, %rax, %r12 ;               \
        adcxq  %rax, %r11 ;                         \
        adoxq  %rbp, %r12 ;                         \
        adcxq  %rbp, %r12 ;                         \
        movq   0x28+P2, %rdx ;                   \
        xorl   %ebp, %ebp ;                         \
        mulxq  P1, %rax, %rbx ;                    \
        adcxq  %rax, %r13 ;                         \
        adoxq  %rbx, %r8 ;                          \
        movq   %r13, 336(%rsp) ;              \
        mulxq  0x8+P1, %rax, %rbx ;                \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rbx, %r9 ;                          \
        mulxq  0x10+P1, %rax, %rbx ;               \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rbx, %r10 ;                         \
        mulxq  0x18+P1, %rax, %rbx ;               \
        adcxq  %rax, %r10 ;                         \
        adoxq  %rbx, %r11 ;                         \
        mulxq  0x20+P1, %rax, %rbx ;               \
        adcxq  %rax, %r11 ;                         \
        adoxq  %rbx, %r12 ;                         \
        mulxq  0x28+P1, %rax, %r13 ;               \
        adcxq  %rax, %r12 ;                         \
        adoxq  %rbp, %r13 ;                         \
        adcxq  %rbp, %r13 ;                         \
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
        addq   296(%rsp), %r15 ;                   \
        adcq   304(%rsp), %rax ;               \
        adcq   312(%rsp), %rbx ;              \
        adcq   320(%rsp), %rcx ;              \
        adcq   328(%rsp), %rdx ;              \
        adcq   336(%rsp), %rbp ;              \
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

// Corresponds to bignum_sqr_p384 except for using %rdi in place of %rsi,
// with the low half of the product stored at %rsp+296

#define sqr_p384(P0,P1)                         \
        movq   P1, %rdx ;                        \
        mulxq  0x8+P1, %rbx, %rbp ;                \
        mulxq  0x18+P1, %r14, %r15 ;               \
        mulxq  0x28+P1, %r13, %r8 ;                \
        movq   0x18+P1, %rdx ;                   \
        mulxq  0x20+P1, %r9, %r10 ;                \
        xorl   %r12d, %r12d ;                       \
        movq   0x10+P1, %rdx ;                   \
        mulxq  P1, %rax, %rcx ;                    \
        adcxq  %rax, %rbp ;                         \
        adoxq  %rcx, %r14 ;                         \
        mulxq  0x8+P1, %rax, %rcx ;                \
        adcxq  %rax, %r14 ;                         \
        adoxq  %rcx, %r15 ;                         \
        movq   0x8+P1, %rdx ;                    \
        mulxq  0x18+P1, %rax, %rcx ;               \
        adcxq  %rax, %r15 ;                         \
        adoxq  %rcx, %r13 ;                         \
        mulxq  0x20+P1, %rax, %rcx ;               \
        adcxq  %rax, %r13 ;                         \
        adoxq  %rcx, %r8 ;                          \
        mulxq  0x28+P1, %rax, %rcx ;               \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rcx, %r9 ;                          \
        adcxq  %r12, %r9 ;                          \
        adoxq  %r12, %r10 ;                         \
        adcxq  %r12, %r10 ;                         \
        xorl   %r12d, %r12d ;                       \
        movq   0x20+P1, %rdx ;                   \
        mulxq  P1, %rax, %rcx ;                    \
        adcxq  %rax, %r15 ;                         \
        adoxq  %rcx, %r13 ;                         \
        movq   0x10+P1, %rdx ;                   \
        mulxq  0x18+P1, %rax, %rcx ;               \
        adcxq  %rax, %r13 ;                         \
        adoxq  %rcx, %r8 ;                          \
        mulxq  0x20+P1, %rax, %rcx ;               \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rcx, %r9 ;                          \
        mulxq  0x28+P1, %rax, %rcx ;               \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rcx, %r10 ;                         \
        movq   0x18+P1, %rdx ;                   \
        mulxq  0x28+P1, %rax, %r11 ;               \
        adcxq  %rax, %r10 ;                         \
        adoxq  %r12, %r11 ;                         \
        movq   0x20+P1, %rdx ;                   \
        mulxq  0x28+P1, %rax, %r12 ;               \
        adcxq  %rax, %r11 ;                         \
        movl   $0, %eax ;                           \
        adoxq  %rax, %r12 ;                         \
        adcxq  %rax, %r12 ;                         \
        xorl   %eax, %eax ;                         \
        movq   P1, %rdx ;                        \
        mulxq  %rdx, %rax, %rdx ;                     \
        movq   %rax, 296(%rsp) ;                   \
        adcxq  %rbx, %rbx ;                         \
        adoxq  %rdx, %rbx ;                         \
        movq   0x8+P1, %rdx ;                    \
        movq   %rbx, 304(%rsp) ;               \
        mulxq  %rdx, %rax, %rdx ;                     \
        adcxq  %rbp, %rbp ;                         \
        adoxq  %rax, %rbp ;                         \
        adcxq  %r14, %r14 ;                         \
        adoxq  %rdx, %r14 ;                         \
        movq   0x10+P1, %rdx ;                   \
        movq   %rbp, 312(%rsp) ;              \
        mulxq  %rdx, %rax, %rdx ;                     \
        adcxq  %r15, %r15 ;                         \
        adoxq  %rax, %r15 ;                         \
        adcxq  %r13, %r13 ;                         \
        adoxq  %rdx, %r13 ;                         \
        movq   0x18+P1, %rdx ;                   \
        movq   %r14, 320(%rsp) ;              \
        mulxq  %rdx, %rax, %rdx ;                     \
        adcxq  %r8, %r8 ;                           \
        adoxq  %rax, %r8 ;                          \
        adcxq  %r9, %r9 ;                           \
        adoxq  %rdx, %r9 ;                          \
        movq   0x20+P1, %rdx ;                   \
        movq   %r15, 328(%rsp) ;              \
        mulxq  %rdx, %rax, %rdx ;                     \
        adcxq  %r10, %r10 ;                         \
        adoxq  %rax, %r10 ;                         \
        adcxq  %r11, %r11 ;                         \
        adoxq  %rdx, %r11 ;                         \
        movq   0x28+P1, %rdx ;                   \
        movq   %r13, 336(%rsp) ;              \
        mulxq  %rdx, %rax, %r13 ;                     \
        adcxq  %r12, %r12 ;                         \
        adoxq  %rax, %r12 ;                         \
        movl   $0, %eax ;                           \
        adcxq  %rax, %r13 ;                         \
        adoxq  %rax, %r13 ;                         \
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
        addq   296(%rsp), %r15 ;                   \
        adcq   304(%rsp), %rax ;               \
        adcq   312(%rsp), %rbx ;              \
        adcq   320(%rsp), %rcx ;              \
        adcq   328(%rsp), %rdx ;              \
        adcq   336(%rsp), %rbp ;              \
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
        movq    40+P1, %rdx ;                   \
        movq    %rdx, %r13 ;                       \
        shrq    $62, %rdx ;                        \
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
        addq    $1, %rdx ;                         \
        subq   P2, %r8 ;                        \
        sbbq   0x8+P2, %r9 ;                    \
        sbbq   0x10+P2, %r10 ;                  \
        sbbq   0x18+P2, %r11 ;                  \
        sbbq   0x20+P2, %r12 ;                  \
        sbbq   0x28+P2, %r13 ;                  \
        sbbq   $0, %rdx ;                           \
        xorq   %rcx, %rcx ;                         \
        movq   $0xffffffff00000001, %rax ;          \
        mulxq  %rax, %rax, %rcx ;                     \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rcx, %r9 ;                          \
        movl   $0xffffffff, %eax ;                  \
        mulxq  %rax, %rax, %rcx ;                     \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rcx, %r10 ;                         \
        adcxq  %rdx, %r10 ;                         \
        movl   $0x0, %eax ;                         \
        movl   $0x0, %ecx ;                         \
        adoxq  %rax, %rax ;                         \
        adcq   %rax, %r11 ;                         \
        adcq   %rcx, %r12 ;                         \
        adcq   %rcx, %r13 ;                         \
        adcq   %rcx, %rcx ;                         \
        subq   $0x1, %rcx ;                         \
        movl   $0xffffffff, %edx ;                  \
        xorq   %rax, %rax ;                         \
        andq   %rcx, %rdx ;                         \
        subq   %rdx, %rax ;                         \
        andq   $0x1, %rcx ;                         \
        subq   %rax, %r8 ;                          \
        movq   %r8, P0 ;                         \
        sbbq   %rdx, %r9 ;                          \
        movq   %r9, 0x8+P0 ;                     \
        sbbq   %rcx, %r10 ;                         \
        movq   %r10, 0x10+P0 ;                   \
        sbbq   $0x0, %r11 ;                         \
        movq   %r11, 0x18+P0 ;                   \
        sbbq   $0x0, %r12 ;                         \
        movq   %r12, 0x20+P0 ;                   \
        sbbq   $0x0, %r13 ;                         \
        movq   %r13, 0x28+P0

// P0 = C * P1 - D * P2

#define cmsub_p384(P0,C,P1,D,P2)                \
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
        movq    $D, %rdx ;                         \
        mulxq   %r8, %r8, %rax ;                     \
        mulxq   %r9, %r9, %rcx ;                     \
        addq    %rax, %r9 ;                        \
        mulxq   %r10, %r10, %rax ;                   \
        adcq    %rcx, %r10 ;                       \
        mulxq   %r11, %r11, %rcx ;                   \
        adcq    %rax, %r11 ;                       \
        mulxq   %r12, %r12, %rax ;                   \
        adcq    %rcx, %r12 ;                       \
        mulxq   %r13, %r13, %r14 ;                   \
        adcq    %rax, %r13 ;                       \
        adcq    $1, %r14 ;                         \
        xorl    %ecx, %ecx ;                       \
        movq    $C, %rdx ;                         \
        mulxq   P1, %rax, %rbx ;                 \
        adcxq   %rax, %r8 ;                        \
        adoxq   %rbx, %r9 ;                        \
        mulxq   8+P1, %rax, %rbx ;               \
        adcxq   %rax, %r9 ;                        \
        adoxq   %rbx, %r10 ;                       \
        mulxq   16+P1, %rax, %rbx ;              \
        adcxq   %rax, %r10 ;                       \
        adoxq   %rbx, %r11 ;                       \
        mulxq   24+P1, %rax, %rbx ;              \
        adcxq   %rax, %r11 ;                       \
        adoxq   %rbx, %r12 ;                       \
        mulxq   32+P1, %rax, %rbx ;              \
        adcxq   %rax, %r12 ;                       \
        adoxq   %rbx, %r13 ;                       \
        mulxq   40+P1, %rax, %rdx ;              \
        adcxq   %rax, %r13 ;                       \
        adoxq   %r14, %rdx ;                       \
        adcxq   %rcx, %rdx ;                       \
        xorq   %rcx, %rcx ;                         \
        movq   $0xffffffff00000001, %rax ;          \
        mulxq  %rax, %rax, %rcx ;                     \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rcx, %r9 ;                          \
        movl   $0xffffffff, %eax ;                  \
        mulxq  %rax, %rax, %rcx ;                     \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rcx, %r10 ;                         \
        adcxq  %rdx, %r10 ;                         \
        movl   $0x0, %eax ;                         \
        movl   $0x0, %ecx ;                         \
        adoxq  %rax, %rax ;                         \
        adcq   %rax, %r11 ;                         \
        adcq   %rcx, %r12 ;                         \
        adcq   %rcx, %r13 ;                         \
        adcq   %rcx, %rcx ;                         \
        subq   $0x1, %rcx ;                         \
        movl   $0xffffffff, %edx ;                  \
        xorq   %rax, %rax ;                         \
        andq   %rcx, %rdx ;                         \
        subq   %rdx, %rax ;                         \
        andq   $0x1, %rcx ;                         \
        subq   %rax, %r8 ;                          \
        movq   %r8, P0 ;                         \
        sbbq   %rdx, %r9 ;                          \
        movq   %r9, 0x8+P0 ;                     \
        sbbq   %rcx, %r10 ;                         \
        movq   %r10, 0x10+P0 ;                   \
        sbbq   $0x0, %r11 ;                         \
        movq   %r11, 0x18+P0 ;                   \
        sbbq   $0x0, %r12 ;                         \
        movq   %r12, 0x20+P0 ;                   \
        sbbq   $0x0, %r13 ;                         \
        movq   %r13, 0x28+P0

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
        xorl    %ecx, %ecx ;                       \
        movq    $3, %rdx ;                         \
        mulxq   P1, %rax, %rbx ;                 \
        adcxq   %rax, %r8 ;                        \
        adoxq   %rbx, %r9 ;                        \
        mulxq   8+P1, %rax, %rbx ;               \
        adcxq   %rax, %r9 ;                        \
        adoxq   %rbx, %r10 ;                       \
        mulxq   16+P1, %rax, %rbx ;              \
        adcxq   %rax, %r10 ;                       \
        adoxq   %rbx, %r11 ;                       \
        mulxq   24+P1, %rax, %rbx ;              \
        adcxq   %rax, %r11 ;                       \
        adoxq   %rbx, %r12 ;                       \
        mulxq   32+P1, %rax, %rbx ;              \
        adcxq   %rax, %r12 ;                       \
        adoxq   %rbx, %r13 ;                       \
        mulxq   40+P1, %rax, %rdx ;              \
        adcxq   %rax, %r13 ;                       \
        adoxq   %r14, %rdx ;                       \
        adcxq   %rcx, %rdx ;                       \
        xorq   %rcx, %rcx ;                         \
        movq   $0xffffffff00000001, %rax ;          \
        mulxq  %rax, %rax, %rcx ;                     \
        adcxq  %rax, %r8 ;                          \
        adoxq  %rcx, %r9 ;                          \
        movl   $0xffffffff, %eax ;                  \
        mulxq  %rax, %rax, %rcx ;                     \
        adcxq  %rax, %r9 ;                          \
        adoxq  %rcx, %r10 ;                         \
        adcxq  %rdx, %r10 ;                         \
        movl   $0x0, %eax ;                         \
        movl   $0x0, %ecx ;                         \
        adoxq  %rax, %rax ;                         \
        adcq   %rax, %r11 ;                         \
        adcq   %rcx, %r12 ;                         \
        adcq   %rcx, %r13 ;                         \
        adcq   %rcx, %rcx ;                         \
        subq   $0x1, %rcx ;                         \
        movl   $0xffffffff, %edx ;                  \
        xorq   %rax, %rax ;                         \
        andq   %rcx, %rdx ;                         \
        subq   %rdx, %rax ;                         \
        andq   $0x1, %rcx ;                         \
        subq   %rax, %r8 ;                          \
        movq   %r8, P0 ;                         \
        sbbq   %rdx, %r9 ;                          \
        movq   %r9, 0x8+P0 ;                     \
        sbbq   %rcx, %r10 ;                         \
        movq   %r10, 0x10+P0 ;                   \
        sbbq   $0x0, %r11 ;                         \
        movq   %r11, 0x18+P0 ;                   \
        sbbq   $0x0, %r12 ;                         \
        movq   %r12, 0x20+P0 ;                   \
        sbbq   $0x0, %r13 ;                         \
        movq   %r13, 0x28+P0

S2N_BN_SYMBOL(p384_jdouble):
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

// t1b = y + z

        add_p384(t1b,y_1,z_1)

// z2 = z^2

        sqr_p384(z2,z_1)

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

// x' = 4 * xy2 - d

        movq    input_z, %rdi
        cmsub41_p384(x_3,xy2,d)

// z_3' = 2 * y * z

        sub_p384(z_3,t1c,y2)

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

S2N_BN_SIZE_DIRECTIVE(p384_jdouble)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
