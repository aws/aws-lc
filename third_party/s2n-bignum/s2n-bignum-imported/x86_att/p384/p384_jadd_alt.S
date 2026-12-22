// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point addition on NIST curve P-384 in Jacobian coordinates
//
//    extern void p384_jadd_alt(uint64_t p3[static 18],
//                              const uint64_t p1[static 18],
//                              const uint64_t p2[static 18]);
//
// Does p3 := p1 + p2 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
//
// Standard x86-64 ABI: RDI = p3, RSI = p1, RDX = p2
// Microsoft x64 ABI:   RCX = p3, RDX = p1, R8 = p2
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jadd_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jadd_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jadd_alt)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48

// Pointer-offset pairs for inputs and outputs
// These assume %rdi = p3, %rsi = p1 and %rcx = p2,
// which needs to be set up explicitly before use.
// The %rdi value never changes, however.

#define x_1 0(%rsi)
#define y_1 NUMSIZE(%rsi)
#define z_1 (2*NUMSIZE)(%rsi)

#define x_2 0(%rcx)
#define y_2 NUMSIZE(%rcx)
#define z_2 (2*NUMSIZE)(%rcx)

#define x_3 0(%rdi)
#define y_3 NUMSIZE(%rdi)
#define z_3 (2*NUMSIZE)(%rdi)

// In one place it's convenient to use another register
// since the squaring function overwrites %rcx

#define z_2_alt (2*NUMSIZE)(%rsi)

// Pointer-offset pairs for temporaries, with some aliasing
// NSPACE is the total stack needed for these temporaries

#define z2sq (NUMSIZE*0)(%rsp)
#define xd (NUMSIZE*0)(%rsp)
#define resz (NUMSIZE*0)(%rsp)

#define y1a (NUMSIZE*1)(%rsp)

#define y2a (NUMSIZE*2)(%rsp)
#define yd (NUMSIZE*2)(%rsp)

#define z1sq (NUMSIZE*3)(%rsp)
#define zz (NUMSIZE*3)(%rsp)
#define zzx2 (NUMSIZE*3)(%rsp)

#define x1a (NUMSIZE*4)(%rsp)
#define zzx1 (NUMSIZE*4)(%rsp)
#define t2 (NUMSIZE*4)(%rsp)
#define resy (NUMSIZE*4)(%rsp)

#define x2a (NUMSIZE*5)(%rsp)
#define t1 (NUMSIZE*5)(%rsp)

#define ww (NUMSIZE*6)(%rsp)
#define resx (NUMSIZE*6)(%rsp)

// Temporaries for the actual input pointers

#define input_x (NUMSIZE*7)(%rsp)
#define input_y (NUMSIZE*7+8)(%rsp)

// The macros mul_p384 and sqr_p384 below use a 48-byte scratch area at
// %rsp+352 for the low half of the product

#define NSPACE 400

// Corresponds to bignum_mul_p384_alt, without its initial "mov %rcx, %rdx",
// with the low half of the product stored at %rsp+352

#define mul_p384(P0,P1,P2)                      \
        movq   P1, %rax ;                        \
        mulq    P2;                  \
        movq   %rax, 352(%rsp) ;                   \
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
        movq   %rbx, 360(%rsp) ;               \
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
        movq   %rbp, 368(%rsp) ;              \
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
        movq   %r14, 376(%rsp) ;              \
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
        movq   %rbx, 384(%rsp) ;              \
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
        movq   %rbp, 392(%rsp) ;              \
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
        movq   %r13, %rsi ;                         \
        shldq  $32, %r12, %rsi ;                      \
        movq   %r13, %r14 ;                         \
        shrq   $32, %r14 ;                          \
        xorl   %r15d, %r15d ;                       \
        subq   %rax, %r15 ;                         \
        sbbq   %rbx, %rax ;                         \
        sbbq   %rcx, %rbx ;                         \
        sbbq   %rdx, %rcx ;                         \
        sbbq   %rbp, %rdx ;                         \
        sbbq   %rsi, %rbp ;                         \
        sbbq   %r14, %rsi ;                         \
        sbbq   $0, %r14 ;                           \
        addq   352(%rsp), %r15 ;                   \
        adcq   360(%rsp), %rax ;               \
        adcq   368(%rsp), %rbx ;              \
        adcq   376(%rsp), %rcx ;              \
        adcq   384(%rsp), %rdx ;              \
        adcq   392(%rsp), %rbp ;              \
        adcq   $1, %rsi ;                           \
        adcq   $0, %r14 ;                           \
        addq   %r8, %r15 ;                          \
        adcq   %r9, %rax ;                          \
        adcq   %r10, %rbx ;                         \
        adcq   %r11, %rcx ;                         \
        adcq   %r12, %rdx ;                         \
        adcq   %r13, %rbp ;                         \
        adcq   $0, %rsi ;                           \
        adcq   $0, %r14 ;                           \
        addq   %r8, %rbx ;                          \
        adcq   %r9, %rcx ;                          \
        adcq   %r10, %rdx ;                         \
        adcq   %r11, %rbp ;                         \
        adcq   %r12, %rsi ;                         \
        adcq   %r13, %r14 ;                         \
        movl   $0, %r8d ;                           \
        adcq   %r8, %r8 ;                           \
        movq   %rsi, %r9 ;                          \
        shlq   $32, %r9 ;                           \
        movq   %r14, %r10 ;                         \
        shldq  $32, %rsi, %r10 ;                      \
        movq   %r8, %r11 ;                          \
        shldq  $32, %r14, %r11 ;                      \
        xorl   %r12d, %r12d ;                       \
        subq   %r9, %r12 ;                          \
        sbbq   %r10, %r9 ;                          \
        sbbq   %r11, %r10 ;                         \
        sbbq   $0, %r11 ;                           \
        addq   %rsi, %r12 ;                         \
        adcq   %r14, %r9 ;                          \
        adcq   %r8, %r10 ;                          \
        adcq   $0, %r11 ;                           \
        addq   %rsi, %r10 ;                         \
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

// Corresponds to bignum_sqr_p384_alt,
// with the low half of the product stored at %rsp+352

#define sqr_p384(P0,P1)                         \
        movq   P1, %rax ;                        \
        mulq   %rax;                             \
        movq   %rax, 352(%rsp) ;                   \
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
        movq   %rbx, 360(%rsp) ;               \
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
        movq   %rbp, 368(%rsp) ;              \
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
        movq   %r14, 376(%rsp) ;              \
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
        movq   %rbx, 384(%rsp) ;              \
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
        movq   %rbp, 392(%rsp) ;              \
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
        movq   %r13, %rsi ;                         \
        shldq  $32, %r12, %rsi ;                      \
        movq   %r13, %r14 ;                         \
        shrq   $32, %r14 ;                          \
        xorl   %r15d, %r15d ;                       \
        subq   %rax, %r15 ;                         \
        sbbq   %rbx, %rax ;                         \
        sbbq   %rcx, %rbx ;                         \
        sbbq   %rdx, %rcx ;                         \
        sbbq   %rbp, %rdx ;                         \
        sbbq   %rsi, %rbp ;                         \
        sbbq   %r14, %rsi ;                         \
        sbbq   $0, %r14 ;                           \
        addq   352(%rsp), %r15 ;                   \
        adcq   360(%rsp), %rax ;               \
        adcq   368(%rsp), %rbx ;              \
        adcq   376(%rsp), %rcx ;              \
        adcq   384(%rsp), %rdx ;              \
        adcq   392(%rsp), %rbp ;              \
        adcq   $1, %rsi ;                           \
        adcq   $0, %r14 ;                           \
        addq   %r8, %r15 ;                          \
        adcq   %r9, %rax ;                          \
        adcq   %r10, %rbx ;                         \
        adcq   %r11, %rcx ;                         \
        adcq   %r12, %rdx ;                         \
        adcq   %r13, %rbp ;                         \
        adcq   $0, %rsi ;                           \
        adcq   $0, %r14 ;                           \
        addq   %r8, %rbx ;                          \
        adcq   %r9, %rcx ;                          \
        adcq   %r10, %rdx ;                         \
        adcq   %r11, %rbp ;                         \
        adcq   %r12, %rsi ;                         \
        adcq   %r13, %r14 ;                         \
        movl   $0, %r8d ;                           \
        adcq   %r8, %r8 ;                           \
        movq   %rsi, %r9 ;                          \
        shlq   $32, %r9 ;                           \
        movq   %r14, %r10 ;                         \
        shldq  $32, %rsi, %r10 ;                      \
        movq   %r8, %r11 ;                          \
        shldq  $32, %r14, %r11 ;                      \
        xorl   %r12d, %r12d ;                       \
        subq   %r9, %r12 ;                          \
        sbbq   %r10, %r9 ;                          \
        sbbq   %r11, %r10 ;                         \
        sbbq   $0, %r11 ;                           \
        addq   %rsi, %r12 ;                         \
        adcq   %r14, %r9 ;                          \
        adcq   %r8, %r10 ;                          \
        adcq   $0, %r11 ;                           \
        addq   %rsi, %r10 ;                         \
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

// Corresponds exactly to bignum_sub_p384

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
        movl   $0xffffffff, %esi ;                  \
        andq   %rsi, %rcx ;                         \
        xorq   %rsi, %rsi ;                         \
        subq   %rcx, %rsi ;                         \
        subq   %rsi, %rax ;                         \
        movq   %rax, P0 ;                        \
        sbbq   %rcx, %rdx ;                         \
        movq   %rdx, 0x8+P0 ;                    \
        sbbq   %rax, %rax ;                         \
        andq   %rsi, %rcx ;                         \
        negq   %rax;                             \
        sbbq   %rcx, %r8 ;                          \
        movq   %r8, 0x10+P0 ;                    \
        sbbq   $0x0, %r9 ;                          \
        movq   %r9, 0x18+P0 ;                    \
        sbbq   $0x0, %r10 ;                         \
        movq   %r10, 0x20+P0 ;                   \
        sbbq   $0x0, %r11 ;                         \
        movq   %r11, 0x28+P0

// Additional macros to help with final multiplexing

#define load6(r0,r1,r2,r3,r4,r5,P)              \
        movq    P, r0 ;                        \
        movq    8+P, r1 ;                      \
        movq    16+P, r2 ;                     \
        movq    24+P, r3 ;                     \
        movq    32+P, r4 ;                     \
        movq    40+P, r5

#define store6(P,r0,r1,r2,r3,r4,r5)             \
        movq    r0, P ;                        \
        movq    r1, 8+P ;                      \
        movq    r2, 16+P ;                     \
        movq    r3, 24+P ;                     \
        movq    r4, 32+P ;                     \
        movq    r5, 40+P ;                     \

#define czload6(r0,r1,r2,r3,r4,r5,P)            \
        cmovzq  P, r0 ;                        \
        cmovzq  8+P, r1 ;                      \
        cmovzq  16+P, r2 ;                     \
        cmovzq  24+P, r3 ;                     \
        cmovzq  32+P, r4 ;                     \
        cmovzq  40+P, r5

#define muxload6(r0,r1,r2,r3,r4,r5,P0,P1,P2)    \
        movq    P0, r0 ;                       \
        cmovbq  P1, r0 ;                       \
        cmovnbe P2, r0 ;                       \
        movq    8+P0, r1 ;                     \
        cmovbq  8+P1, r1 ;                     \
        cmovnbe 8+P2, r1 ;                     \
        movq    16+P0, r2 ;                    \
        cmovbq  16+P1, r2 ;                    \
        cmovnbe 16+P2, r2 ;                    \
        movq    24+P0, r3 ;                    \
        cmovbq  24+P1, r3 ;                    \
        cmovnbe 24+P2, r3 ;                    \
        movq    32+P0, r4 ;                    \
        cmovbq  32+P1, r4 ;                    \
        cmovnbe 32+P2, r4 ;                    \
        movq    40+P0, r5 ;                    \
        cmovbq  40+P1, r5 ;                    \
        cmovnbe 40+P2, r5

S2N_BN_SYMBOL(p384_jadd_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

// Save registers and make room on stack for temporary variables
// Put the input arguments in non-volatile places on the stack

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)

        CFI_DEC_RSP(NSPACE)

        movq    %rsi, input_x
        movq    %rdx, input_y

// Main code, just a sequence of basic field operations
// 8 * multiply + 3 * square + 7 * subtract
        movq    input_y, %rsi
        sqr_p384(z2sq,z_2_alt)
        movq    input_x, %rsi
        movq    input_y, %rcx
        mul_p384(y1a,z_2,y_1)
        movq    input_x, %rsi
        movq    input_y, %rcx
        mul_p384(y2a,z_1,y_2)
        movq    input_x, %rsi
        sqr_p384(z1sq,z_1)
        movq    input_x, %rsi
        mul_p384(x1a,z2sq,x_1)
        movq    input_y, %rcx
        mul_p384(x2a,z1sq,x_2)
        mul_p384(y1a,z2sq,y1a)
        sub_p384(xd,x2a,x1a)
        mul_p384(y2a,z1sq,y2a)
        sub_p384(yd,y2a,y1a)
        sqr_p384(zz,xd)
        sqr_p384(ww,yd)
        mul_p384(zzx1,zz,x1a)
        mul_p384(zzx2,zz,x2a)
        sub_p384(resx,ww,zzx1)
        sub_p384(t1,zzx2,zzx1)
        sub_p384(resx,resx,zzx2)
        movq    input_x, %rsi
        mul_p384(xd,xd,z_1)
        mul_p384(t1,t1,y1a)
        sub_p384(t2,zzx1,resx)
        movq    input_y, %rcx
        mul_p384(resz,xd,z_2)
        mul_p384(t2,yd,t2)
        sub_p384(resy,t2,t1)

// Load in the z coordinates of the inputs to check for P1 = 0 and P2 = 0
// The condition codes get set by a comparison (P2 != 0) - (P1 != 0)
// So "NBE" <=> ~(CF \/ ZF) <=> P1 = 0 /\ ~(P2 = 0)
// and "B"  <=> CF          <=> ~(P1 = 0) /\ P2 = 0
// and "Z"  <=> ZF          <=> (P1 = 0 <=> P2 = 0)
// Multiplex the z outputs accordingly and re-store in resz

        movq    input_y, %rcx
        load6(%r8,%r9,%r10,%r11,%rbx,%rbp,z_2)
        movq    %r8, %rax
        movq    %r9, %rdx
        orq     %r10, %rax
        orq     %r11, %rdx
        orq     %rbx, %rax
        orq     %rbp, %rdx
        orq     %rdx, %rax
        negq    %rax
        sbbq    %rax, %rax

        movq    input_x, %rsi
        load6(%r12,%r13,%r14,%r15,%rdx,%rcx,z_1)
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

        czload6(%r8,%r9,%r10,%r11,%rbx,%rbp,resz)
        store6(resz,%r8,%r9,%r10,%r11,%rbx,%rbp)

// Multiplex the x and y outputs too, keeping the results in registers

        movq    input_y, %rcx
        movq    input_x, %rsi
        muxload6(%r8,%r9,%r10,%r11,%rbx,%rbp,resx,x_1,x_2)
        muxload6(%r12,%r13,%r14,%r15,%rdx,%rax,resy,y_1,y_2)

// Finally store back the multiplexed values

        store6(x_3,%r8,%r9,%r10,%r11,%rbx,%rbp)
        load6(%r8,%r9,%r10,%r11,%rbx,%rbp,resz)
        store6(y_3,%r12,%r13,%r14,%r15,%rdx,%rax)
        store6(z_3,%r8,%r9,%r10,%r11,%rbx,%rbp)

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

S2N_BN_SIZE_DIRECTIVE(p384_jadd_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
