// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for P-384
// Input scalar[6], point[18]; output res[18]
//
// extern void p384_jscalarmul
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18]);
//
// Input and output points are assumed to be in Jacobian form, with each
// point argument a triple (x,y,z) representing the affine point (x/z^2,y/z^3)
// when z is nonzero or the point at infinity (group identity) if z = 0.
// The coordinates are in the usual (non-Montgomery) form; the Montgomery-
// domain analog is p384_montjscalarmul.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-384, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_384) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point
// ----------------------------------------------------------------------------


#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmul)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmul)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmul)


        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48
#define JACSIZE (3*NUMSIZE)

// Safe copies of input res and additional values in variables.

#define bf x22
#define sgn x23
#define j x24
#define res x25

// Intermediate variables on the stack.
// The table is 16 entries, each of size JACSIZE = 3 * NUMSIZE

#define scalarb sp, #(0*NUMSIZE)
#define acc sp, #(1*NUMSIZE)
#define tabent sp, #(4*NUMSIZE)

#define tab sp, #(7*NUMSIZE)

// The y and z coordinates of the first table entry, so entry I has its
// coordinates at tab+JACSIZE*I, taby+JACSIZE*I and tabz+JACSIZE*I. (The
// AWS-LC FIPS delocator rejects longer forms like tab+JACSIZE*I+NUMSIZE.)

#define taby sp, #(8*NUMSIZE)
#define tabz sp, #(9*NUMSIZE)

// Temporaries for the conversion of the table to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of
// the current z coordinate together with its square and cube.

#define prodz sp, #(55*NUMSIZE)
#define invp sp, #(70*NUMSIZE)
#define invz sp, #(71*NUMSIZE)
#define invz2 sp, #(72*NUMSIZE)
#define invz3 sp, #(73*NUMSIZE)

#define NSPACE 74*NUMSIZE

// Avoid using .rep for the sake of the BoringSSL/AWS-LC delocator,
// which doesn't accept repetitions, assembler macros etc.

#define selectblock(I)                            \
        cmp     bf, #(1*I) __LF                      \
        ldp     x20, x21, [x19] __LF                 \
        csel    x0, x20, x0, eq __LF                 \
        csel    x1, x21, x1, eq __LF                 \
        ldp     x20, x21, [x19, #16] __LF            \
        csel    x2, x20, x2, eq __LF                 \
        csel    x3, x21, x3, eq __LF                 \
        ldp     x20, x21, [x19, #32] __LF            \
        csel    x4, x20, x4, eq __LF                 \
        csel    x5, x21, x5, eq __LF                 \
        ldp     x20, x21, [x19, #48] __LF            \
        csel    x6, x20, x6, eq __LF                 \
        csel    x7, x21, x7, eq __LF                 \
        ldp     x20, x21, [x19, #64] __LF            \
        csel    x8, x20, x8, eq __LF                 \
        csel    x9, x21, x9, eq __LF                 \
        ldp     x20, x21, [x19, #80] __LF            \
        csel    x10, x20, x10, eq __LF               \
        csel    x11, x21, x11, eq __LF               \
        ldp     x20, x21, [x19, #96] __LF            \
        csel    x12, x20, x12, eq __LF               \
        csel    x13, x21, x13, eq __LF               \
        ldp     x20, x21, [x19, #112] __LF           \
        csel    x14, x20, x14, eq __LF               \
        csel    x15, x21, x15, eq __LF               \
        ldp     x20, x21, [x19, #128] __LF           \
        csel    x16, x20, x16, eq __LF               \
        csel    x17, x21, x17, eq __LF               \
        add     x19, x19, #JACSIZE

// The same for the main loop's affine table entries (x and y only)

#define selectblock_xy(I)                            \
        cmp     bf, #(1*I) __LF                      \
        ldp     x20, x21, [x19] __LF                 \
        csel    x0, x20, x0, eq __LF                 \
        csel    x1, x21, x1, eq __LF                 \
        ldp     x20, x21, [x19, #16] __LF            \
        csel    x2, x20, x2, eq __LF                 \
        csel    x3, x21, x3, eq __LF                 \
        ldp     x20, x21, [x19, #32] __LF            \
        csel    x4, x20, x4, eq __LF                 \
        csel    x5, x21, x5, eq __LF                 \
        ldp     x20, x21, [x19, #48] __LF            \
        csel    x6, x20, x6, eq __LF                 \
        csel    x7, x21, x7, eq __LF                 \
        ldp     x20, x21, [x19, #64] __LF            \
        csel    x8, x20, x8, eq __LF                 \
        csel    x9, x21, x9, eq __LF                 \
        ldp     x20, x21, [x19, #80] __LF            \
        csel    x10, x20, x10, eq __LF               \
        csel    x11, x21, x11, eq __LF               \
        add     x19, x19, #JACSIZE

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                            \
        movk    nn, n1, lsl #16 __LF                                   \
        movk    nn, n2, lsl #32 __LF                                   \
        movk    nn, n3, lsl #48

S2N_BN_SYMBOL(p384_jscalarmul):
        CFI_START

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument; others get processed early.

        mov     res, x0

// Reduce the input scalar mod n_384, i.e. conditionally subtract n_384.
// Store it to "scalarb".

        ldp     x3, x4, [x1]
        movbig(x15, #0xecec, #0x196a, #0xccc5, #0x2973)
        ldp     x5, x6, [x1, #16]
        movbig(x16, #0x581a, #0x0db2, #0x48b0, #0xa77a)
        ldp     x7, x8, [x1, #32]
        movbig(x17, #0xc763, #0x4d81, #0xf437, #0x2ddf)

        subs    x9, x3, x15
        sbcs    x10, x4, x16
        sbcs    x11, x5, x17
        adcs    x12, x6, xzr
        adcs    x13, x7, xzr
        adcs    x14, x8, xzr

        csel    x3, x3, x9, cc
        csel    x4, x4, x10, cc
        csel    x5, x5, x11, cc
        csel    x6, x6, x12, cc
        csel    x7, x7, x13, cc
        csel    x8, x8, x14, cc

        stp     x3, x4, [scalarb]
        stp     x5, x6, [scalarb+16]
        stp     x7, x8, [scalarb+32]

// Set the tab[0] table entry to the input point = 1 * P

        ldp     x10, x11, [x2]
        stp     x10, x11, [tab]
        ldp     x12, x13, [x2, #16]
        stp     x12, x13, [tab+16]
        ldp     x14, x15, [x2, #32]
        stp     x14, x15, [tab+32]

        ldp     x10, x11, [x2, #48]
        stp     x10, x11, [tab+48]
        ldp     x12, x13, [x2, #64]
        stp     x12, x13, [tab+64]
        ldp     x14, x15, [x2, #80]
        stp     x14, x15, [tab+80]

        ldp     x10, x11, [x2, #96]
        stp     x10, x11, [tab+96]
        ldp     x12, x13, [x2, #112]
        stp     x12, x13, [tab+112]
        ldp     x14, x15, [x2, #128]
        stp     x14, x15, [tab+128]

// Compute and record tab[1] = 2 * p, ..., tab[15] = 16 * P

        add     x0, tab+JACSIZE*1
        add     x1, tab
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, tab+JACSIZE*2
        add     x1, tab+JACSIZE*1
        add     x2, tab
        CFI_BL(Lp384_jscalarmul_p384_jadd)

        add     x0, tab+JACSIZE*3
        add     x1, tab+JACSIZE*1
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, tab+JACSIZE*4
        add     x1, tab+JACSIZE*3
        add     x2, tab
        CFI_BL(Lp384_jscalarmul_p384_jadd)

        add     x0, tab+JACSIZE*5
        add     x1, tab+JACSIZE*2
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, tab+JACSIZE*6
        add     x1, tab+JACSIZE*5
        add     x2, tab
        CFI_BL(Lp384_jscalarmul_p384_jadd)

        add     x0, tab+JACSIZE*7
        add     x1, tab+JACSIZE*3
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, tab+JACSIZE*8
        add     x1, tab+JACSIZE*7
        add     x2, tab
        CFI_BL(Lp384_jscalarmul_p384_jadd)

        add     x0, tab+JACSIZE*9
        add     x1, tab+JACSIZE*4
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, tab+JACSIZE*10
        add     x1, tab+JACSIZE*9
        add     x2, tab
        CFI_BL(Lp384_jscalarmul_p384_jadd)

        add     x0, tab+JACSIZE*11
        add     x1, tab+JACSIZE*5
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, tab+JACSIZE*12
        add     x1, tab+JACSIZE*11
        add     x2, tab
        CFI_BL(Lp384_jscalarmul_p384_jadd)

        add     x0, tab+JACSIZE*13
        add     x1, tab+JACSIZE*6
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, tab+JACSIZE*14
        add     x1, tab+JACSIZE*13
        add     x2, tab
        CFI_BL(Lp384_jscalarmul_p384_jadd)

        add     x0, tab+JACSIZE*15
        add     x1, tab+JACSIZE*7
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

// Add the recoding constant sum_i(16 * 32^i) to the scalar to allow signed
// digits. The digits of the constant, in lowest-to-highest order, are as
// follows; they are generated dynamically since none is a simple ARM load.
//
// 0x0842108421084210
// 0x1084210842108421
// 0x2108421084210842
// 0x4210842108421084
// 0x8421084210842108
// 0x0842108421084210

        ldp     x0, x1, [scalarb]
        ldp     x2, x3, [scalarb+16]
        ldp     x4, x5, [scalarb+32]
        movbig(x8, #0x1084, #0x2108, #0x4210, #0x8421)
        adds    x0, x0, x8, lsr #1
        adcs    x1, x1, x8
        lsl     x8, x8, #1
        adcs    x2, x2, x8
        lsl     x8, x8, #1
        adcs    x3, x3, x8
        lsl     x8, x8, #1
        adcs    x4, x4, x8
        lsr     x8, x8, #4
        adcs    x5, x5, x8
        cset    x6, cs

// Record the top bitfield then shift the whole scalar left 4 bits
// to align the top of the next bitfield with the MSB (bits 379..383).

        extr    bf, x6, x5, #60
        extr    x5, x5, x4, #60
        extr    x4, x4, x3, #60
        extr    x3, x3, x2, #60
        extr    x2, x2, x1, #60
        extr    x1, x1, x0, #60
        lsl     x0, x0, #4
        stp     x0, x1, [scalarb]
        stp     x2, x3, [scalarb+16]
        stp     x4, x5, [scalarb+32]

// Initialize the accumulator to the corresponding entry using constant-time
// lookup in the table. This top digit, uniquely, is not recoded so there is
// no sign adjustment to make.

        mov     x0, xzr
        mov     x1, xzr
        mov     x2, xzr
        mov     x3, xzr
        mov     x4, xzr
        mov     x5, xzr
        mov     x6, xzr
        mov     x7, xzr
        mov     x8, xzr
        mov     x9, xzr
        mov     x10, xzr
        mov     x11, xzr
        mov     x12, xzr
        mov     x13, xzr
        mov     x14, xzr
        mov     x15, xzr
        mov     x16, xzr
        mov     x17, xzr

        add     x19, tab

        selectblock(1)
        selectblock(2)
        selectblock(3)
        selectblock(4)
        selectblock(5)
        selectblock(6)
        selectblock(7)
        selectblock(8)
        selectblock(9)
        selectblock(10)
        selectblock(11)
        selectblock(12)
        selectblock(13)
        selectblock(14)
        selectblock(15)
        selectblock(16)

        stp     x0, x1, [acc]
        stp     x2, x3, [acc+16]
        stp     x4, x5, [acc+32]
        stp     x6, x7, [acc+48]
        stp     x8, x9, [acc+64]
        stp     x10, x11, [acc+80]
        stp     x12, x13, [acc+96]
        stp     x14, x15, [acc+112]
        stp     x16, x17, [acc+128]

// Convert the table entries to affine form with a single modular inversion
// (Montgomery's simultaneous inversion trick). If P is not the point at
// infinity it has prime order n_384, so all the table entries are finite and
// all their z coordinates are nonzero. If P is the point at infinity the
// affine table is garbage, but that case is detected and fixed at the end.
//
// First compute the prefix products z_0 * ... * z_k for k = 1, ..., 15
// (multiplications modulo p_384 throughout).

        add     x0, prodz
        add     x1, tabz
        add     x2, tabz+JACSIZE*1
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*1
        add     x1, prodz
        add     x2, tabz+JACSIZE*2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*2
        add     x1, prodz+NUMSIZE*1
        add     x2, tabz+JACSIZE*3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*3
        add     x1, prodz+NUMSIZE*2
        add     x2, tabz+JACSIZE*4
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*4
        add     x1, prodz+NUMSIZE*3
        add     x2, tabz+JACSIZE*5
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*5
        add     x1, prodz+NUMSIZE*4
        add     x2, tabz+JACSIZE*6
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*6
        add     x1, prodz+NUMSIZE*5
        add     x2, tabz+JACSIZE*7
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*7
        add     x1, prodz+NUMSIZE*6
        add     x2, tabz+JACSIZE*8
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*8
        add     x1, prodz+NUMSIZE*7
        add     x2, tabz+JACSIZE*9
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*9
        add     x1, prodz+NUMSIZE*8
        add     x2, tabz+JACSIZE*10
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*10
        add     x1, prodz+NUMSIZE*9
        add     x2, tabz+JACSIZE*11
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*11
        add     x1, prodz+NUMSIZE*10
        add     x2, tabz+JACSIZE*12
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*12
        add     x1, prodz+NUMSIZE*11
        add     x2, tabz+JACSIZE*13
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*13
        add     x1, prodz+NUMSIZE*12
        add     x2, tabz+JACSIZE*14
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, prodz+NUMSIZE*14
        add     x1, prodz+NUMSIZE*13
        add     x2, tabz+JACSIZE*15
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Invert the full product

        add     x0, invp
        add     x1, prodz+NUMSIZE*14
        CFI_BL(Lp384_jscalarmul_bignum_inv_p384)

// Now for k = 15, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert tab[k] in place, x := x / z_k^2, y := y / z_k^3.
// Finally convert tab[0] the same way using invp = 1 / z_0.

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*13
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*15
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[15]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*15
        add     x1, tab+JACSIZE*15
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*15
        add     x1, taby+JACSIZE*15
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*12
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*14
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[14]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*14
        add     x1, tab+JACSIZE*14
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*14
        add     x1, taby+JACSIZE*14
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*11
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*13
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[13]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*13
        add     x1, tab+JACSIZE*13
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*13
        add     x1, taby+JACSIZE*13
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*10
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*12
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[12]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*12
        add     x1, tab+JACSIZE*12
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*12
        add     x1, taby+JACSIZE*12
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*9
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*11
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[11]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*11
        add     x1, tab+JACSIZE*11
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*11
        add     x1, taby+JACSIZE*11
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*8
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*10
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[10]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*10
        add     x1, tab+JACSIZE*10
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*10
        add     x1, taby+JACSIZE*10
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*7
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*9
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[9]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*9
        add     x1, tab+JACSIZE*9
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*9
        add     x1, taby+JACSIZE*9
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*6
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*8
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[8]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*8
        add     x1, tab+JACSIZE*8
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*8
        add     x1, taby+JACSIZE*8
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*5
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*7
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[7]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*7
        add     x1, tab+JACSIZE*7
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*7
        add     x1, taby+JACSIZE*7
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*4
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*6
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[6]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*6
        add     x1, tab+JACSIZE*6
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*6
        add     x1, taby+JACSIZE*6
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*5
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[5]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*5
        add     x1, tab+JACSIZE*5
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*5
        add     x1, taby+JACSIZE*5
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*4
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[4]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*4
        add     x1, tab+JACSIZE*4
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*4
        add     x1, taby+JACSIZE*4
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*1
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[3]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*3
        add     x1, tab+JACSIZE*3
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*3
        add     x1, taby+JACSIZE*3
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[2]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*2
        add     x1, tab+JACSIZE*2
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*2
        add     x1, taby+JACSIZE*2
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, tabz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*1
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[1]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab+JACSIZE*1
        add     x1, tab+JACSIZE*1
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby+JACSIZE*1
        add     x1, taby+JACSIZE*1
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

// Convert tab[0]

        add     x0, invz2
        add     x1, invp
        add     x2, invp
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invp
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, tab
        add     x1, tab
        add     x2, invz2
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        add     x0, taby
        add     x1, taby
        add     x2, invz3
        CFI_BL(Lp384_jscalarmul_bignum_mul_p384)

        mov     j, #380

// Main loop over size-5 bitfields: double 5 times then add signed digit
// At each stage we shift the scalar left by 5 bits so we can simply pick
// the top 5 bits as the bitfield, saving some fiddle over indexing.

Lp384_jscalarmul_mainloop:
        sub     j, j, #5

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_jscalarmul_p384_jdouble)

// Choose the bitfield and adjust it to sign and magnitude

        ldp     x0, x1, [scalarb]
        ldp     x2, x3, [scalarb+16]
        ldp     x4, x5, [scalarb+32]
        lsr     bf, x5, #59
        extr    x5, x5, x4, #59
        extr    x4, x4, x3, #59
        extr    x3, x3, x2, #59
        extr    x2, x2, x1, #59
        extr    x1, x1, x0, #59
        lsl     x0, x0, #5
        stp     x0, x1, [scalarb]
        stp     x2, x3, [scalarb+16]
        stp     x4, x5, [scalarb+32]

        subs    bf, bf, #16
        cset    sgn, lo                 // sgn = sign of digit (1 = negative)
        cneg    bf, bf, lo              // bf = absolute value of digit

// Conditionally select the affine table entry tab[i-1] = i * P in constant
// time; for a zero digit this gives x = y = 0 (not a point on the curve).

        mov     x0, xzr
        mov     x1, xzr
        mov     x2, xzr
        mov     x3, xzr
        mov     x4, xzr
        mov     x5, xzr
        mov     x6, xzr
        mov     x7, xzr
        mov     x8, xzr
        mov     x9, xzr
        mov     x10, xzr
        mov     x11, xzr

        add     x19, tab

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

        stp     x0, x1, [tabent]
        stp     x2, x3, [tabent+16]
        stp     x4, x5, [tabent+32]

        mov     x0, #0x00000000ffffffff
        subs    x0, x0, x6
        orr     x12, x6, x7
        mov     x1, #0xffffffff00000000
        sbcs    x1, x1, x7
        orr     x13, x8, x9
        mov     x2, #0xfffffffffffffffe
        sbcs    x2, x2, x8
        orr     x14, x10, x11
        mov     x5, #0xffffffffffffffff
        sbcs    x3, x5, x9
        orr     x12, x12, x13
        sbcs    x4, x5, x10
        orr     x12, x12, x14
        sbcs    x5, x5, x11

        cmp     sgn, xzr
        ccmp    x12, xzr, #4, ne

        csel    x6, x0, x6, ne
        csel    x7, x1, x7, ne
        csel    x8, x2, x8, ne
        csel    x9, x3, x9, ne
        csel    x10, x4, x10, ne
        csel    x11, x5, x11, ne

        stp     x6, x7, [tabent+48]
        stp     x8, x9, [tabent+64]
        stp     x10, x11, [tabent+80]

// Add the entry to the accumulator with a mixed addition, putting the
// result in "tabent", then take that as the new accumulator unless the
// digit was zero, in which case the accumulator is left unchanged.

        add     x0, tabent
        add     x1, acc
        add     x2, tabent
        CFI_BL(Lp384_jscalarmul_p384_jmixadd)

        cmp     bf, xzr
        ldp     x0, x1, [acc]
        ldp     x2, x3, [tabent]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc]
        ldp     x0, x1, [acc+16]
        ldp     x2, x3, [tabent+16]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc+16]
        ldp     x0, x1, [acc+32]
        ldp     x2, x3, [tabent+32]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc+32]
        ldp     x0, x1, [acc+48]
        ldp     x2, x3, [tabent+48]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc+48]
        ldp     x0, x1, [acc+64]
        ldp     x2, x3, [tabent+64]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc+64]
        ldp     x0, x1, [acc+80]
        ldp     x2, x3, [tabent+80]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc+80]
        ldp     x0, x1, [acc+96]
        ldp     x2, x3, [tabent+96]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc+96]
        ldp     x0, x1, [acc+112]
        ldp     x2, x3, [tabent+112]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc+112]
        ldp     x0, x1, [acc+128]
        ldp     x2, x3, [tabent+128]
        csel    x0, x0, x2, eq
        csel    x1, x1, x3, eq
        stp     x0, x1, [acc+128]

        cbnz    j, Lp384_jscalarmul_mainloop

// That's the end of the main loop, and we just need to copy the result
// in "acc" to the output. However, if the input point was the point at
// infinity (z = 0, still intact in tab[0]) the affine table was garbage,
// so in that case return the point at infinity, all coordinates zero.

        ldp     x0, x1, [tab+96]
        ldp     x2, x3, [tab+112]
        ldp     x4, x5, [tab+128]
        orr     x0, x0, x1
        orr     x2, x2, x3
        orr     x4, x4, x5
        orr     x0, x0, x2
        orr     x0, x0, x4
        cmp     x0, xzr

        ldp     x0, x1, [acc]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res]
        ldp     x0, x1, [acc+16]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res, #16]
        ldp     x0, x1, [acc+32]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res, #32]
        ldp     x0, x1, [acc+48]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res, #48]
        ldp     x0, x1, [acc+64]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res, #64]
        ldp     x0, x1, [acc+80]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res, #80]
        ldp     x0, x1, [acc+96]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res, #96]
        ldp     x0, x1, [acc+112]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res, #112]
        ldp     x0, x1, [acc+128]
        csel    x0, x0, xzr, ne
        csel    x1, x1, xzr, ne
        stp     x0, x1, [res, #128]

// Restore stack and registers and return

        CFI_INC_SP(NSPACE)
        CFI_POP2(x25,x30)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmul)

// Local copies of subroutines, complete clones at the moment

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_p384_jadd)

Lp384_jscalarmul_p384_jadd:
        CFI_START
        CFI_DEC_SP(480)
        CFI_STACKSAVE2X(x19,x20,400,408)
        CFI_STACKSAVE2X(x21,x22,416,424)
        CFI_STACKSAVE2X(x23,x24,432,440)
        CFI_STACKSAVE2X(x25,x26,448,456)
        CFI_STACKSAVE2X(x27,x28,464,472)
        mov     x27, x1
        mov     x28, x2
        ldp     x3, x4, [x27, #96]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        subs    x9, x3, x6
        ldr     q1, [x27, #96]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x27, #112]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x27, #128]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [x28, #96]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x28, #112]
        ldp     x7, x8, [x28, #128]
        subs    x9, x3, x6
        ldr     q1, [x28, #96]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x28, #112]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x28, #128]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #304]
        stp     x1, x3, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x3, x4, [x28, #96]
        ldp     x5, x6, [x28, #112]
        ldp     x7, x8, [x28, #128]
        ldp     x9, x10, [x27, #48]
        ldp     x11, x12, [x27, #64]
        ldp     x13, x14, [x27, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x28, #96]
        umulh   x14, x4, x8
        ldr     q1, [x27, #48]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x28, #112]
        cinv    x17, x17, cc
        ldr     q3, [x27, #64]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x28, #128]
        adcs    x15, x15, x16
        ldr     q5, [x27, #80]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x28, #96]
        ldp     x19, x20, [x27, #48]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x28, #96]
        ldr     x17, [x28, #112]
        ldr     x19, [x27, #48]
        ldr     x20, [x27, #64]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x28, #104]
        ldp     x19, x20, [x27, #56]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x28, #120]
        ldp     x20, x21, [x27, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x28, #120]
        ldr     x19, [x28, #136]
        ldr     x20, [x27, #72]
        ldr     x21, [x27, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x28, #128]
        ldp     x2, x19, [x27, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #352]
        stp     x3, x2, [sp, #368]
        stp     x4, x5, [sp, #384]
        ldp     x3, x4, [x27, #96]
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        ldp     x9, x10, [x28, #48]
        ldp     x11, x12, [x28, #64]
        ldp     x13, x14, [x28, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x27, #96]
        umulh   x14, x4, x8
        ldr     q1, [x28, #48]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x27, #112]
        cinv    x17, x17, cc
        ldr     q3, [x28, #64]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x27, #128]
        adcs    x15, x15, x16
        ldr     q5, [x28, #80]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x27, #96]
        ldp     x19, x20, [x28, #48]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x27, #96]
        ldr     x17, [x27, #112]
        ldr     x19, [x28, #48]
        ldr     x20, [x28, #64]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x27, #104]
        ldp     x19, x20, [x28, #56]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x27, #120]
        ldp     x20, x21, [x28, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x27, #120]
        ldr     x19, [x27, #136]
        ldr     x20, [x28, #72]
        ldr     x21, [x28, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x27, #128]
        ldp     x2, x19, [x28, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [x28]
        ldp     x11, x12, [x28, #16]
        ldp     x13, x14, [x28, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #64]
        umulh   x14, x4, x8
        ldr     q1, [x28]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #80]
        cinv    x17, x17, cc
        ldr     q3, [x28, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #96]
        adcs    x15, x15, x16
        ldr     q5, [x28, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #64]
        ldp     x19, x20, [x28]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #64]
        ldr     x17, [sp, #80]
        ldr     x19, [x28]
        ldr     x20, [x28, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #72]
        ldp     x19, x20, [x28, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [x28, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        ldr     x20, [x28, #24]
        ldr     x21, [x28, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [x28, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x27]
        ldp     x11, x12, [x27, #16]
        ldp     x13, x14, [x27, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [x27]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [x27, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [x27, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [x27]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [x27]
        ldr     x20, [x27, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [x27, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x27, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [x27, #24]
        ldr     x21, [x27, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [x27, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        ldp     x11, x12, [sp, #128]
        ldp     x13, x14, [sp, #144]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #64]
        umulh   x14, x4, x8
        ldr     q1, [sp, #112]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #80]
        cinv    x17, x17, cc
        ldr     q3, [sp, #128]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #96]
        adcs    x15, x15, x16
        ldr     q5, [sp, #144]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #64]
        ldp     x19, x20, [sp, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #64]
        ldr     x17, [sp, #80]
        ldr     x19, [sp, #112]
        ldr     x20, [sp, #128]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #72]
        ldp     x19, x20, [sp, #120]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [sp, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        ldr     x20, [sp, #136]
        ldr     x21, [sp, #152]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [sp, #144]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [sp, #352]
        ldp     x11, x12, [sp, #368]
        ldp     x13, x14, [sp, #384]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [sp, #352]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [sp, #368]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [sp, #384]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [sp, #352]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [sp, #352]
        ldr     x20, [sp, #368]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [sp, #360]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [sp, #376]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [sp, #376]
        ldr     x21, [sp, #392]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [sp, #384]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #352]
        stp     x3, x2, [sp, #368]
        stp     x4, x5, [sp, #384]
        ldp     x5, x6, [sp, #160]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [sp, #288]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x5, x6, [sp, #112]
        ldp     x4, x3, [sp, #352]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #128]
        ldp     x4, x3, [sp, #368]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #144]
        ldp     x4, x3, [sp, #384]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #112]
        stp     x7, x8, [sp, #128]
        stp     x9, x10, [sp, #144]
        ldp     x3, x4, [sp, #304]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        subs    x9, x3, x6
        ldr     q1, [sp, #304]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #320]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #336]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #208]
        stp     x1, x3, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #112]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        subs    x9, x3, x6
        ldr     q1, [sp, #112]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #128]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #144]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [sp, #256]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [sp, #272]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [sp, #288]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #256]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [sp, #256]
        ldr     x20, [sp, #272]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [sp, #264]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #280]
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #288]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #192]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [sp, #160]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [sp, #176]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [sp, #192]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #160]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [sp, #160]
        ldr     x20, [sp, #176]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [sp, #168]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [sp, #184]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #184]
        ldr     x21, [sp, #200]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #192]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #288]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #160]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [sp, #288]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #208]
        stp     x7, x8, [sp, #224]
        stp     x9, x10, [sp, #240]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x27, #96]
        ldp     x11, x12, [x27, #112]
        ldp     x13, x14, [x27, #128]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [x27, #96]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [x27, #112]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [x27, #128]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [x27, #96]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [x27, #96]
        ldr     x20, [x27, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [x27, #104]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x27, #120]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [x27, #120]
        ldr     x21, [x27, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [x27, #128]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #160]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #176]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #192]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #96]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [sp, #352]
        ldp     x11, x12, [sp, #368]
        ldp     x13, x14, [sp, #384]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [sp, #352]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [sp, #368]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [sp, #384]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #352]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [sp, #352]
        ldr     x20, [sp, #368]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [sp, #360]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [sp, #376]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #376]
        ldr     x21, [sp, #392]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #384]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #208]
        stp     x3, x2, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x28, #96]
        ldp     x11, x12, [x28, #112]
        ldp     x13, x14, [x28, #128]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [x28, #96]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [x28, #112]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [x28, #128]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [x28, #96]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [x28, #96]
        ldr     x20, [x28, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [x28, #104]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x28, #120]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [x28, #120]
        ldr     x21, [x28, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [x28, #128]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x3, x4, [sp, #112]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #112]
        umulh   x14, x4, x8
        ldr     q1, [sp, #256]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #128]
        cinv    x17, x17, cc
        ldr     q3, [sp, #272]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #144]
        adcs    x15, x15, x16
        ldr     q5, [sp, #288]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #112]
        ldp     x19, x20, [sp, #256]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #112]
        ldr     x17, [sp, #128]
        ldr     x19, [sp, #256]
        ldr     x20, [sp, #272]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #120]
        ldp     x19, x20, [sp, #264]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #136]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #136]
        ldr     x19, [sp, #152]
        ldr     x20, [sp, #280]
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #144]
        ldp     x2, x19, [sp, #288]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #208]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #224]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #240]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x24, x1, [x27, #96]
        ldp     x2, x3, [x27, #112]
        ldp     x4, x5, [x27, #128]
        orr     x20, x24, x1
        orr     x21, x2, x3
        orr     x22, x4, x5
        orr     x20, x20, x21
        orr     x20, x20, x22
        cmp     x20, xzr
        cset    x20, ne
        ldp     x6, x7, [x28, #96]
        ldp     x8, x9, [x28, #112]
        ldp     x10, x11, [x28, #128]
        orr     x21, x6, x7
        orr     x22, x8, x9
        orr     x23, x10, x11
        orr     x21, x21, x22
        orr     x21, x21, x23
        cmp     x21, xzr
        cset    x21, ne
        cmp     x21, x20
        ldp     x12, x13, [sp, #304]
        csel    x12, x24, x12, lo
        csel    x13, x1, x13, lo
        csel    x12, x6, x12, hi
        csel    x13, x7, x13, hi
        ldp     x14, x15, [sp, #320]
        csel    x14, x2, x14, lo
        csel    x15, x3, x15, lo
        csel    x14, x8, x14, hi
        csel    x15, x9, x15, hi
        ldp     x16, x17, [sp, #336]
        csel    x16, x4, x16, lo
        csel    x17, x5, x17, lo
        csel    x16, x10, x16, hi
        csel    x17, x11, x17, hi
        ldp     x20, x21, [x27]
        ldp     x24, x1, [sp, #64]
        csel    x24, x20, x24, lo
        csel    x1, x21, x1, lo
        ldp     x20, x21, [x28]
        csel    x24, x20, x24, hi
        csel    x1, x21, x1, hi
        ldp     x20, x21, [x27, #16]
        ldp     x2, x3, [sp, #80]
        csel    x2, x20, x2, lo
        csel    x3, x21, x3, lo
        ldp     x20, x21, [x28, #16]
        csel    x2, x20, x2, hi
        csel    x3, x21, x3, hi
        ldp     x20, x21, [x27, #32]
        ldp     x4, x5, [sp, #96]
        csel    x4, x20, x4, lo
        csel    x5, x21, x5, lo
        ldp     x20, x21, [x28, #32]
        csel    x4, x20, x4, hi
        csel    x5, x21, x5, hi
        ldp     x20, x21, [x27, #48]
        ldp     x6, x7, [sp, #256]
        csel    x6, x20, x6, lo
        csel    x7, x21, x7, lo
        ldp     x20, x21, [x28, #48]
        csel    x6, x20, x6, hi
        csel    x7, x21, x7, hi
        ldp     x20, x21, [x27, #64]
        ldp     x8, x9, [sp, #272]
        csel    x8, x20, x8, lo
        csel    x9, x21, x9, lo
        ldp     x20, x21, [x28, #64]
        csel    x8, x20, x8, hi
        csel    x9, x21, x9, hi
        ldp     x20, x21, [x27, #80]
        ldp     x10, x11, [sp, #288]
        csel    x10, x20, x10, lo
        csel    x11, x21, x11, lo
        ldp     x20, x21, [x28, #80]
        csel    x10, x20, x10, hi
        csel    x11, x21, x11, hi
        stp     x24, x1, [x0]
        stp     x2, x3, [x0, #16]
        stp     x4, x5, [x0, #32]
        stp     x6, x7, [x0, #48]
        stp     x8, x9, [x0, #64]
        stp     x10, x11, [x0, #80]
        stp     x12, x13, [x0, #96]
        stp     x14, x15, [x0, #112]
        stp     x16, x17, [x0, #128]
        CFI_STACKLOAD2(x19,x20,400)
        CFI_STACKLOAD2(x21,x22,416)
        CFI_STACKLOAD2(x23,x24,432)
        CFI_STACKLOAD2(x25,x26,448)
        CFI_STACKLOAD2(x27,x28,464)
        CFI_INC_SP(480)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_p384_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_p384_jdouble)

Lp384_jscalarmul_p384_jdouble:
        CFI_START
        CFI_DEC_SP(480)
        CFI_STACKSAVE2X(x19,x20,400,408)
        CFI_STACKSAVE2X(x21,x22,416,424)
        CFI_STACKSAVE2X(x23,x24,432,440)
        CFI_STACKSAVE2X(x25,x26,448,456)
        CFI_STACKSAVE2X(x27,x28,464,472)
        mov     x27, x0
        mov     x28, x1
        ldp     x3, x4, [x28, #96]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x28, #112]
        ldp     x7, x8, [x28, #128]
        subs    x9, x3, x6
        ldr     q1, [x28, #96]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x28, #112]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x28, #128]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [x28, #48]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x28, #64]
        ldp     x7, x8, [x28, #80]
        subs    x9, x3, x6
        ldr     q1, [x28, #48]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x28, #64]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x28, #80]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #112]
        stp     x1, x3, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x5, x6, [x28]
        ldp     x4, x3, [sp, #64]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x28, #16]
        ldp     x4, x3, [sp, #80]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x28, #32]
        ldp     x4, x3, [sp, #96]
        adcs    x9, x9, x4
        adcs    x10, x10, x3
        csetm   x3, cs
        mov     x4, #0xffffffff
        and     x4, x4, x3
        subs    x5, x5, x4
        eor     x4, x4, x3
        sbcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        sbcs    x9, x9, x3
        sbc     x10, x10, x3
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x5, x6, [x28]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x28, #16]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x28, #32]
        ldp     x4, x3, [sp, #96]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [sp, #256]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [sp, #272]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [sp, #288]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [sp, #256]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [sp, #256]
        ldr     x20, [sp, #272]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [sp, #264]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [sp, #280]
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [sp, #288]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x5, x6, [x28, #48]
        ldp     x4, x3, [x28, #96]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x28, #64]
        ldp     x4, x3, [x28, #112]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x28, #80]
        ldp     x4, x3, [x28, #128]
        adcs    x9, x9, x4
        adcs    x10, x10, x3
        adc     x3, xzr, xzr
        mov     x4, #0xffffffff
        cmp     x5, x4
        mov     x4, #0xffffffff00000000
        sbcs    xzr, x6, x4
        mov     x4, #0xfffffffffffffffe
        sbcs    xzr, x7, x4
        adcs    xzr, x8, xzr
        adcs    xzr, x9, xzr
        adcs    xzr, x10, xzr
        adcs    x3, x3, xzr
        csetm   x3, ne
        mov     x4, #0xffffffff
        and     x4, x4, x3
        subs    x5, x5, x4
        eor     x4, x4, x3
        sbcs    x6, x6, x4
        mov     x4, #0xfffffffffffffffe
        and     x4, x4, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        sbcs    x9, x9, x3
        sbc     x10, x10, x3
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x3, x4, [sp, #160]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [sp, #192]
        subs    x9, x3, x6
        ldr     q1, [sp, #160]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #176]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #192]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #352]
        stp     x1, x3, [sp, #368]
        stp     x4, x5, [sp, #384]
        ldp     x3, x4, [x28]
        ldp     x5, x6, [x28, #16]
        ldp     x7, x8, [x28, #32]
        ldp     x9, x10, [sp, #112]
        ldp     x11, x12, [sp, #128]
        ldp     x13, x14, [sp, #144]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x28]
        umulh   x14, x4, x8
        ldr     q1, [sp, #112]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x28, #16]
        cinv    x17, x17, cc
        ldr     q3, [sp, #128]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x28, #32]
        adcs    x15, x15, x16
        ldr     q5, [sp, #144]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x28]
        ldp     x19, x20, [sp, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x28]
        ldr     x17, [x28, #16]
        ldr     x19, [sp, #112]
        ldr     x20, [sp, #128]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x28, #8]
        ldp     x19, x20, [sp, #120]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x28, #24]
        ldp     x20, x21, [sp, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x28, #24]
        ldr     x19, [x28, #40]
        ldr     x20, [sp, #136]
        ldr     x21, [sp, #152]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x28, #32]
        ldp     x2, x19, [sp, #144]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #208]
        stp     x3, x2, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #304]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        subs    x9, x3, x6
        ldr     q1, [sp, #304]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #320]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #336]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #256]
        stp     x1, x3, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x0, x1, [sp, #352]
        mov     x6, #0x00000000ffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #368]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #384]
        sbcs    x10, x13, x0
        sbc     x11, x13, x1
        mov     x12, 9
        mul     x0, x12, x6
        mul     x1, x12, x7
        mul     x2, x12, x8
        mul     x3, x12, x9
        mul     x4, x12, x10
        mul     x5, x12, x11
        umulh   x6, x12, x6
        umulh   x7, x12, x7
        umulh   x8, x12, x8
        umulh   x9, x12, x9
        umulh   x10, x12, x10
        umulh   x12, x12, x11
        adds    x1, x1, x6
        adcs    x2, x2, x7
        adcs    x3, x3, x8
        adcs    x4, x4, x9
        adcs    x5, x5, x10
        mov     x6, #1
        adc     x6, x12, x6
        ldp     x8, x9, [sp, #208]
        ldp     x10, x11, [sp, #224]
        ldp     x12, x13, [sp, #240]
        mov     x14, 12
        mul     x15, x14, x8
        umulh   x8, x14, x8
        adds    x0, x0, x15
        mul     x15, x14, x9
        umulh   x9, x14, x9
        adcs    x1, x1, x15
        mul     x15, x14, x10
        umulh   x10, x14, x10
        adcs    x2, x2, x15
        mul     x15, x14, x11
        umulh   x11, x14, x11
        adcs    x3, x3, x15
        mul     x15, x14, x12
        umulh   x12, x14, x12
        adcs    x4, x4, x15
        mul     x15, x14, x13
        umulh   x13, x14, x13
        adcs    x5, x5, x15
        adc     x6, x6, xzr
        adds    x1, x1, x8
        adcs    x2, x2, x9
        adcs    x3, x3, x10
        adcs    x4, x4, x11
        adcs    x5, x5, x12
        adcs    x6, x6, x13
        lsl     x7, x6, #32
        subs    x8, x6, x7
        sbc     x7, x7, xzr
        adds    x0, x0, x8
        adcs    x1, x1, x7
        adcs    x2, x2, x6
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        csetm   x6, cc
        mov     x7, #0xffffffff
        and     x7, x7, x6
        adds    x0, x0, x7
        eor     x7, x7, x6
        adcs    x1, x1, x7
        mov     x7, #0xfffffffffffffffe
        and     x7, x7, x6
        adcs    x2, x2, x7
        adcs    x3, x3, x6
        adcs    x4, x4, x6
        adc     x5, x5, x6
        stp     x0, x1, [sp, #352]
        stp     x2, x3, [sp, #368]
        stp     x4, x5, [sp, #384]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #96]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x3, x4, [sp, #112]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        subs    x9, x3, x6
        ldr     q1, [sp, #112]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #128]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #144]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #256]
        stp     x1, x3, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x5, x6, [sp, #304]
        ldp     x4, x3, [sp, #112]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #320]
        ldp     x4, x3, [sp, #128]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #336]
        ldp     x4, x3, [sp, #144]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [x27, #96]
        stp     x7, x8, [x27, #112]
        stp     x9, x10, [x27, #128]
        ldp     x3, x4, [sp, #352]
        ldp     x5, x6, [sp, #368]
        ldp     x7, x8, [sp, #384]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #192]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #352]
        umulh   x14, x4, x8
        ldr     q1, [sp, #160]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #368]
        cinv    x17, x17, cc
        ldr     q3, [sp, #176]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #384]
        adcs    x15, x15, x16
        ldr     q5, [sp, #192]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [sp, #160]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #352]
        ldr     x17, [sp, #368]
        ldr     x19, [sp, #160]
        ldr     x20, [sp, #176]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #360]
        ldp     x19, x20, [sp, #168]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #376]
        ldp     x20, x21, [sp, #184]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #376]
        ldr     x19, [sp, #392]
        ldr     x20, [sp, #184]
        ldr     x21, [sp, #200]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #384]
        ldp     x2, x19, [sp, #192]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x1, x2, [sp, #208]
        ldp     x3, x4, [sp, #224]
        ldp     x5, x6, [sp, #240]
        lsl     x0, x1, #2
        ldp     x7, x8, [sp, #352]
        subs    x0, x0, x7
        extr    x1, x2, x1, #62
        sbcs    x1, x1, x8
        ldp     x7, x8, [sp, #368]
        extr    x2, x3, x2, #62
        sbcs    x2, x2, x7
        extr    x3, x4, x3, #62
        sbcs    x3, x3, x8
        extr    x4, x5, x4, #62
        ldp     x7, x8, [sp, #384]
        sbcs    x4, x4, x7
        extr    x5, x6, x5, #62
        sbcs    x5, x5, x8
        lsr     x6, x6, #62
        adc     x6, x6, xzr
        lsl     x7, x6, #32
        subs    x8, x6, x7
        sbc     x7, x7, xzr
        adds    x0, x0, x8
        adcs    x1, x1, x7
        adcs    x2, x2, x6
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        csetm   x8, cc
        mov     x9, #0xffffffff
        and     x9, x9, x8
        adds    x0, x0, x9
        eor     x9, x9, x8
        adcs    x1, x1, x9
        mov     x9, #0xfffffffffffffffe
        and     x9, x9, x8
        adcs    x2, x2, x9
        adcs    x3, x3, x8
        adcs    x4, x4, x8
        adc     x5, x5, x8
        stp     x0, x1, [x27]
        stp     x2, x3, [x27, #16]
        stp     x4, x5, [x27, #32]
        ldp     x0, x1, [sp, #256]
        mov     x6, #0x00000000ffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #272]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #288]
        sbcs    x10, x13, x0
        sbc     x11, x13, x1
        lsl     x0, x6, #3
        extr    x1, x7, x6, #61
        extr    x2, x8, x7, #61
        extr    x3, x9, x8, #61
        extr    x4, x10, x9, #61
        extr    x5, x11, x10, #61
        lsr     x6, x11, #61
        add     x6, x6, #1
        ldp     x8, x9, [sp, #304]
        ldp     x10, x11, [sp, #320]
        ldp     x12, x13, [sp, #336]
        mov     x14, 3
        mul     x15, x14, x8
        umulh   x8, x14, x8
        adds    x0, x0, x15
        mul     x15, x14, x9
        umulh   x9, x14, x9
        adcs    x1, x1, x15
        mul     x15, x14, x10
        umulh   x10, x14, x10
        adcs    x2, x2, x15
        mul     x15, x14, x11
        umulh   x11, x14, x11
        adcs    x3, x3, x15
        mul     x15, x14, x12
        umulh   x12, x14, x12
        adcs    x4, x4, x15
        mul     x15, x14, x13
        umulh   x13, x14, x13
        adcs    x5, x5, x15
        adc     x6, x6, xzr
        adds    x1, x1, x8
        adcs    x2, x2, x9
        adcs    x3, x3, x10
        adcs    x4, x4, x11
        adcs    x5, x5, x12
        adcs    x6, x6, x13
        lsl     x7, x6, #32
        subs    x8, x6, x7
        sbc     x7, x7, xzr
        adds    x0, x0, x8
        adcs    x1, x1, x7
        adcs    x2, x2, x6
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        csetm   x6, cc
        mov     x7, #0xffffffff
        and     x7, x7, x6
        adds    x0, x0, x7
        eor     x7, x7, x6
        adcs    x1, x1, x7
        mov     x7, #0xfffffffffffffffe
        and     x7, x7, x6
        adcs    x2, x2, x7
        adcs    x3, x3, x6
        adcs    x4, x4, x6
        adc     x5, x5, x6
        stp     x0, x1, [x27, #48]
        stp     x2, x3, [x27, #64]
        stp     x4, x5, [x27, #80]
        CFI_STACKLOAD2(x19,x20,400)
        CFI_STACKLOAD2(x21,x22,416)
        CFI_STACKLOAD2(x23,x24,432)
        CFI_STACKLOAD2(x25,x26,448)
        CFI_STACKLOAD2(x27,x28,464)
        CFI_INC_SP(480)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_p384_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_p384_jmixadd)

Lp384_jscalarmul_p384_jmixadd:
        CFI_START
        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,352,360)
        CFI_STACKSAVE2X(x21,x22,368,376)
        CFI_STACKSAVE2X(x23,x24,384,392)
        CFI_STACKSAVE2X(x25,x26,400,408)
        CFI_STACKSAVE2X(x27,x28,416,424)
        mov     x27, x1
        mov     x28, x2
        ldp     x3, x4, [x27, #96]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        subs    x9, x3, x6
        ldr     q1, [x27, #96]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [x27, #112]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [x27, #128]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [x27, #96]
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        ldp     x9, x10, [x28, #48]
        ldp     x11, x12, [x28, #64]
        ldp     x13, x14, [x28, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x27, #96]
        umulh   x14, x4, x8
        ldr     q1, [x28, #48]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x27, #112]
        cinv    x17, x17, cc
        ldr     q3, [x28, #64]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x27, #128]
        adcs    x15, x15, x16
        ldr     q5, [x28, #80]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x27, #96]
        ldp     x19, x20, [x28, #48]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x27, #96]
        ldr     x17, [x27, #112]
        ldr     x19, [x28, #48]
        ldr     x20, [x28, #64]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x27, #104]
        ldp     x19, x20, [x28, #56]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x27, #120]
        ldp     x20, x21, [x28, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x27, #120]
        ldr     x19, [x27, #136]
        ldr     x20, [x28, #72]
        ldr     x21, [x28, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x27, #128]
        ldp     x2, x19, [x28, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [x28]
        ldp     x11, x12, [x28, #16]
        ldp     x13, x14, [x28, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #64]
        umulh   x14, x4, x8
        ldr     q1, [x28]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #80]
        cinv    x17, x17, cc
        ldr     q3, [x28, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #96]
        adcs    x15, x15, x16
        ldr     q5, [x28, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #64]
        ldp     x19, x20, [x28]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #64]
        ldr     x17, [sp, #80]
        ldr     x19, [x28]
        ldr     x20, [x28, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #72]
        ldp     x19, x20, [x28, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [x28, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        ldr     x20, [x28, #24]
        ldr     x21, [x28, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [x28, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        ldp     x11, x12, [sp, #128]
        ldp     x13, x14, [sp, #144]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #64]
        umulh   x14, x4, x8
        ldr     q1, [sp, #112]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #80]
        cinv    x17, x17, cc
        ldr     q3, [sp, #128]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #96]
        adcs    x15, x15, x16
        ldr     q5, [sp, #144]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #64]
        ldp     x19, x20, [sp, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #64]
        ldr     x17, [sp, #80]
        ldr     x19, [sp, #112]
        ldr     x20, [sp, #128]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #72]
        ldp     x19, x20, [sp, #120]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [sp, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        ldr     x20, [sp, #136]
        ldr     x21, [sp, #152]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [sp, #144]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x5, x6, [sp, #160]
        ldp     x4, x3, [x27]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [x27, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [x27, #32]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        stp     x9, x10, [sp, #336]
        ldp     x5, x6, [sp, #112]
        ldp     x4, x3, [x27, #48]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #128]
        ldp     x4, x3, [x27, #64]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #144]
        ldp     x4, x3, [x27, #80]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #112]
        stp     x7, x8, [sp, #128]
        stp     x9, x10, [sp, #144]
        ldp     x3, x4, [sp, #304]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        subs    x9, x3, x6
        ldr     q1, [sp, #304]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #320]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #336]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #208]
        stp     x1, x3, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #112]
        movi    v0.2d, #0xffffffff
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        subs    x9, x3, x6
        ldr     q1, [sp, #112]
        sbcs    x10, x4, x7
        sbcs    x11, x5, x8
        csetm   x12, cc
        ext     v2.16b, v1.16b, v1.16b, #8
        eor     x9, x9, x12
        eor     x10, x10, x12
        eor     x11, x11, x12
        shrn    v3.2s, v1.2d, #32
        subs    x9, x9, x12
        sbcs    x10, x10, x12
        sbc     x11, x11, x12
        zip1    v1.2s, v1.2s, v2.2s
        mul     x12, x3, x4
        umulh   x13, x3, x4
        mul     x14, x3, x5
        umull   v2.2d, v3.2s, v3.2s
        umulh   x3, x3, x5
        mul     x15, x4, x5
        umulh   x4, x4, x5
        umull   v3.2d, v3.2s, v1.2s
        adds    x5, x13, x14
        adcs    x3, x3, x15
        adc     x4, x4, xzr
        umull   v1.2d, v1.2s, v1.2s
        adds    x12, x12, x12
        adcs    x5, x5, x5
        adcs    x3, x3, x3
        mov     v4.16b, v3.16b
        adcs    x4, x4, x4
        adc     x13, xzr, xzr
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x14, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x15, v2.d[0]
        mov     x16, v1.d[1]
        mov     x17, v2.d[1]
        ldr     q1, [sp, #128]
        ext     v2.16b, v1.16b, v1.16b, #8
        shrn    v3.2s, v1.2d, #32
        zip1    v1.2s, v1.2s, v2.2s
        umull   v2.2d, v3.2s, v3.2s
        umull   v3.2d, v3.2s, v1.2s
        umull   v1.2d, v1.2s, v1.2s
        mov     v4.16b, v3.16b
        usra    v4.2d, v1.2d, #32
        and     v5.16b, v4.16b, v0.16b
        add     v3.2d, v5.2d, v3.2d
        usra    v2.2d, v3.2d, #32
        sli     v1.2d, v3.2d, #32
        mov     x19, v1.d[0]
        usra    v2.2d, v4.2d, #32
        mov     x20, v2.d[0]
        adds    x12, x12, x15
        ldr     q3, [sp, #144]
        adcs    x1, x5, x16
        adcs    x3, x3, x17
        adcs    x4, x4, x19
        ext     v4.16b, v3.16b, v3.16b, #8
        adc     x5, x13, x20
        adds    x13, x14, x3
        adcs    x15, x12, x4
        shrn    v5.2s, v3.2d, #32
        adcs    x16, x1, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        zip1    v3.2s, v3.2s, v4.2s
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x7
        umull   v4.2d, v5.2s, v5.2s
        umulh   x20, x6, x7
        mul     x21, x6, x8
        umulh   x6, x6, x8
        umull   v5.2d, v5.2s, v3.2s
        mul     x22, x7, x8
        umulh   x7, x7, x8
        adds    x8, x20, x21
        umull   v3.2d, v3.2s, v3.2s
        adcs    x6, x6, x22
        adc     x7, x7, xzr
        adds    x19, x19, x19
        mov     v6.16b, v5.16b
        adcs    x8, x8, x8
        adcs    x6, x6, x6
        adcs    x7, x7, x7
        usra    v6.2d, v3.2d, #32
        adc     x20, xzr, xzr
        mov     x21, v1.d[1]
        mov     x22, v2.d[1]
        and     v0.16b, v6.16b, v0.16b
        add     v0.2d, v0.2d, v5.2d
        usra    v4.2d, v0.2d, #32
        sli     v3.2d, v0.2d, #32
        mov     x23, v3.d[0]
        usra    v4.2d, v6.2d, #32
        mov     x24, v4.d[0]
        mov     x25, v3.d[1]
        mov     x26, v4.d[1]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [x27]
        ldp     x11, x12, [x27, #16]
        ldp     x13, x14, [x27, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [x27]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [x27, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [x27, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [x27]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [x27]
        ldr     x20, [x27, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [x27, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [x27, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [x27, #24]
        ldr     x21, [x27, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [x27, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #192]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [sp, #160]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [sp, #176]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [sp, #192]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [sp, #160]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [sp, #160]
        ldr     x20, [sp, #176]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [sp, #168]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [sp, #184]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #184]
        ldr     x21, [sp, #200]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #192]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #288]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #160]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [sp, #288]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #208]
        stp     x7, x8, [sp, #224]
        stp     x9, x10, [sp, #240]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x27, #96]
        ldp     x11, x12, [x27, #112]
        ldp     x13, x14, [x27, #128]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #304]
        umulh   x14, x4, x8
        ldr     q1, [x27, #96]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #320]
        cinv    x17, x17, cc
        ldr     q3, [x27, #112]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #336]
        adcs    x15, x15, x16
        ldr     q5, [x27, #128]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #304]
        ldp     x19, x20, [x27, #96]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #304]
        ldr     x17, [sp, #320]
        ldr     x19, [x27, #96]
        ldr     x20, [x27, #112]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #312]
        ldp     x19, x20, [x27, #104]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x27, #120]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     x20, [x27, #120]
        ldr     x21, [x27, #136]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        ldp     x2, x19, [x27, #128]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        stp     x4, x5, [sp, #336]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #160]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #176]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #192]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #96]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [x27, #48]
        ldp     x11, x12, [x27, #64]
        ldp     x13, x14, [x27, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #208]
        umulh   x14, x4, x8
        ldr     q1, [x27, #48]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #224]
        cinv    x17, x17, cc
        ldr     q3, [x27, #64]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #240]
        adcs    x15, x15, x16
        ldr     q5, [x27, #80]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #208]
        ldp     x19, x20, [x27, #48]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #208]
        ldr     x17, [sp, #224]
        ldr     x19, [x27, #48]
        ldr     x20, [x27, #64]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #216]
        ldp     x19, x20, [x27, #56]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldp     x20, x21, [x27, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     x19, [sp, #248]
        ldr     x20, [x27, #72]
        ldr     x21, [x27, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [x27, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #208]
        stp     x3, x2, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #112]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [sp, #112]
        umulh   x14, x4, x8
        ldr     q1, [sp, #256]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [sp, #128]
        cinv    x17, x17, cc
        ldr     q3, [sp, #272]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [sp, #144]
        adcs    x15, x15, x16
        ldr     q5, [sp, #288]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [sp, #112]
        ldp     x19, x20, [sp, #256]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [sp, #112]
        ldr     x17, [sp, #128]
        ldr     x19, [sp, #256]
        ldr     x20, [sp, #272]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [sp, #120]
        ldp     x19, x20, [sp, #264]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #136]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #136]
        ldr     x19, [sp, #152]
        ldr     x20, [sp, #280]
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #144]
        ldp     x2, x19, [sp, #288]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #208]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        ldp     x4, x3, [sp, #224]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #240]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #256]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x24, x1, [x27, #96]
        ldp     x2, x3, [x27, #112]
        ldp     x4, x5, [x27, #128]
        orr     x6, x24, x1
        orr     x7, x2, x3
        orr     x8, x4, x5
        orr     x6, x6, x7
        orr     x6, x6, x8
        cmp     x6, xzr
        ldp     x24, x1, [sp, #64]
        ldp     x19, x20, [x28]
        csel    x24, x24, x19, ne
        csel    x1, x1, x20, ne
        ldp     x2, x3, [sp, #80]
        ldp     x19, x20, [x28, #16]
        csel    x2, x2, x19, ne
        csel    x3, x3, x20, ne
        ldp     x4, x5, [sp, #96]
        ldp     x19, x20, [x28, #32]
        csel    x4, x4, x19, ne
        csel    x5, x5, x20, ne
        ldp     x6, x7, [sp, #256]
        ldp     x19, x20, [x28, #48]
        csel    x6, x6, x19, ne
        csel    x7, x7, x20, ne
        ldp     x8, x9, [sp, #272]
        ldp     x19, x20, [x28, #64]
        csel    x8, x8, x19, ne
        csel    x9, x9, x20, ne
        ldp     x10, x11, [sp, #288]
        ldp     x19, x20, [x28, #80]
        csel    x10, x10, x19, ne
        csel    x11, x11, x20, ne
        ldp     x12, x13, [sp, #304]
        mov     x19, #1
        csel    x12, x12, x19, ne
        csel    x13, x13, xzr, ne
        ldp     x14, x15, [sp, #320]
        csel    x14, x14, xzr, ne
        csel    x15, x15, xzr, ne
        ldp     x16, x17, [sp, #336]
        csel    x16, x16, xzr, ne
        csel    x17, x17, xzr, ne
        stp     x24, x1, [x0]
        stp     x2, x3, [x0, #16]
        stp     x4, x5, [x0, #32]
        stp     x6, x7, [x0, #48]
        stp     x8, x9, [x0, #64]
        stp     x10, x11, [x0, #80]
        stp     x12, x13, [x0, #96]
        stp     x14, x15, [x0, #112]
        stp     x16, x17, [x0, #128]
        CFI_STACKLOAD2(x19,x20,352)
        CFI_STACKLOAD2(x21,x22,368)
        CFI_STACKLOAD2(x23,x24,384)
        CFI_STACKLOAD2(x25,x26,400)
        CFI_STACKLOAD2(x27,x28,416)
        CFI_INC_SP(432)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_p384_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_bignum_inv_p384)

Lp384_jscalarmul_bignum_inv_p384:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_DEC_SP(256)
        mov     x20, x0
        mov     x10, #0x00000000ffffffff
        mov     x11, #0xffffffff00000000
        mov     x12, #0xfffffffffffffffe
        mov     x15, #0xffffffffffffffff
        stp     x10, x11, [sp]
        stp     x12, x15, [sp, #16]
        stp     x15, x15, [sp, #32]
        str     xzr, [sp, #48]
        ldp     x2, x3, [x1]
        subs    x10, x2, x10
        sbcs    x11, x3, x11
        ldp     x4, x5, [x1, #16]
        sbcs    x12, x4, x12
        sbcs    x13, x5, x15
        ldp     x6, x7, [x1, #32]
        sbcs    x14, x6, x15
        sbcs    x15, x7, x15
        csel    x2, x2, x10, cc
        csel    x3, x3, x11, cc
        csel    x4, x4, x12, cc
        csel    x5, x5, x13, cc
        csel    x6, x6, x14, cc
        csel    x7, x7, x15, cc
        stp     x2, x3, [sp, #64]
        stp     x4, x5, [sp, #80]
        stp     x6, x7, [sp, #96]
        str     xzr, [sp, #112]
        stp     xzr, xzr, [sp, #128]
        stp     xzr, xzr, [sp, #144]
        stp     xzr, xzr, [sp, #160]
        mov     x10, #2048
        stp     xzr, x10, [sp, #192]
        stp     xzr, xzr, [sp, #208]
        stp     xzr, xzr, [sp, #224]
        mov     x21, #15
        mov     x22, #1
        b       Lp384_jscalarmul_inv_midloop
Lp384_jscalarmul_inv_loop:
        cmp     x10, xzr
        csetm   x14, mi
        cneg    x10, x10, mi
        cmp     x11, xzr
        csetm   x15, mi
        cneg    x11, x11, mi
        cmp     x12, xzr
        csetm   x16, mi
        cneg    x12, x12, mi
        cmp     x13, xzr
        csetm   x17, mi
        cneg    x13, x13, mi
        and     x0, x10, x14
        and     x1, x11, x15
        add     x9, x0, x1
        and     x0, x12, x16
        and     x1, x13, x17
        add     x19, x0, x1
        ldr     x7, [sp]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #64]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        adc     x2, x2, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x19, x0
        adc     x3, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x7, [sp, #8]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #72]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [sp]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [sp, #64]
        ldr     x7, [sp, #16]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #80]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [sp, #8]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [sp, #72]
        ldr     x7, [sp, #24]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #88]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [sp, #16]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [sp, #80]
        ldr     x7, [sp, #32]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #96]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [sp, #24]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [sp, #88]
        ldr     x7, [sp, #40]
        eor     x1, x7, x14
        ldr     x23, [sp, #48]
        eor     x2, x23, x14
        and     x2, x2, x10
        neg     x2, x2
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, x2, x1
        ldr     x8, [sp, #104]
        eor     x1, x8, x15
        ldr     x24, [sp, #112]
        eor     x0, x24, x15
        and     x0, x0, x11
        sub     x2, x2, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [sp, #32]
        extr    x4, x2, x4, #59
        str     x4, [sp, #40]
        asr     x2, x2, #59
        str     x2, [sp, #48]
        eor     x1, x7, x16
        eor     x4, x23, x16
        and     x4, x4, x12
        neg     x4, x4
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x5, x0
        adc     x4, x4, x1
        eor     x1, x8, x17
        eor     x0, x24, x17
        and     x0, x0, x13
        sub     x4, x4, x0
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        adc     x4, x4, x1
        extr    x6, x5, x6, #59
        str     x6, [sp, #96]
        extr    x5, x4, x5, #59
        str     x5, [sp, #104]
        asr     x4, x4, #59
        str     x4, [sp, #112]
        ldr     x7, [sp, #128]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #192]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #128]
        adc     x2, x2, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x19, x0
        adc     x3, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        str     x5, [sp, #192]
        adc     x3, x3, x1
        ldr     x7, [sp, #136]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #200]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #136]
        adc     x6, x6, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x3, x3, x0
        str     x3, [sp, #200]
        adc     x4, x4, x1
        ldr     x7, [sp, #144]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #208]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #144]
        adc     x5, x5, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x4, x4, x0
        str     x4, [sp, #208]
        adc     x2, x2, x1
        ldr     x7, [sp, #152]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #216]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        str     x5, [sp, #152]
        adc     x3, x3, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x2, x2, x0
        str     x2, [sp, #216]
        adc     x6, x6, x1
        ldr     x7, [sp, #160]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #224]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x3, x3, x0
        str     x3, [sp, #160]
        adc     x4, x4, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x6, x6, x0
        str     x6, [sp, #224]
        adc     x5, x5, x1
        ldr     x7, [sp, #168]
        eor     x1, x7, x14
        and     x2, x14, x10
        neg     x2, x2
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, x2, x1
        ldr     x8, [sp, #232]
        eor     x1, x8, x15
        and     x0, x15, x11
        sub     x2, x2, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #168]
        adc     x2, x2, x1
        str     x2, [sp, #176]
        eor     x1, x7, x16
        and     x4, x16, x12
        neg     x4, x4
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x5, x0
        adc     x4, x4, x1
        eor     x1, x8, x17
        and     x0, x17, x13
        sub     x4, x4, x0
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        str     x5, [sp, #232]
        adc     x4, x4, x1
        str     x4, [sp, #240]
        ldp     x0, x1, [sp, #128]
        ldp     x2, x3, [sp, #144]
        ldp     x4, x5, [sp, #160]
        ldr     x6, [sp, #176]
        mov     x7, #0xe000000000000000
        adds    x0, x0, x7
        mov     x8, #0x000000001fffffff
        adcs    x1, x1, x8
        mov     x9, #0xffffffffe0000000
        bic     x9, x9, #0x2000000000000000
        adcs    x2, x2, x9
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        mov     x7, #0x1fffffffffffffff
        adc     x6, x6, x7
        add     x0, x0, x0, lsl #32
        mov     x7, #0xffffffff00000001
        umulh   x7, x7, x0
        mov     x8, #0x00000000ffffffff
        mul     x9, x8, x0
        umulh   x8, x8, x0
        adds    x7, x7, x9
        adcs    x8, x8, x0
        cset    x9, cs
        adds    x6, x6, x0
        cset    x0, cs
        subs    x1, x1, x7
        sbcs    x2, x2, x8
        sbcs    x3, x3, x9
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x0, x0, xzr
        neg     x0, x0
        and     x7, x0, #0x00000000ffffffff
        and     x8, x0, #0xffffffff00000000
        and     x9, x0, #0xfffffffffffffffe
        subs    x1, x1, x7
        sbcs    x2, x2, x8
        sbcs    x3, x3, x9
        sbcs    x4, x4, x0
        sbcs    x5, x5, x0
        sbc     x6, x6, x0
        stp     x1, x2, [sp, #128]
        stp     x3, x4, [sp, #144]
        stp     x5, x6, [sp, #160]
        ldp     x0, x1, [sp, #192]
        ldp     x2, x3, [sp, #208]
        ldp     x4, x5, [sp, #224]
        ldr     x6, [sp, #240]
        mov     x7, #0xe000000000000000
        adds    x0, x0, x7
        mov     x8, #0x000000001fffffff
        adcs    x1, x1, x8
        mov     x9, #0xffffffffe0000000
        bic     x9, x9, #0x2000000000000000
        adcs    x2, x2, x9
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        mov     x7, #0x1fffffffffffffff
        adc     x6, x6, x7
        add     x0, x0, x0, lsl #32
        mov     x7, #0xffffffff00000001
        umulh   x7, x7, x0
        mov     x8, #0x00000000ffffffff
        mul     x9, x8, x0
        umulh   x8, x8, x0
        adds    x7, x7, x9
        adcs    x8, x8, x0
        cset    x9, cs
        adds    x6, x6, x0
        cset    x0, cs
        subs    x1, x1, x7
        sbcs    x2, x2, x8
        sbcs    x3, x3, x9
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x0, x0, xzr
        neg     x0, x0
        and     x7, x0, #0x00000000ffffffff
        and     x8, x0, #0xffffffff00000000
        and     x9, x0, #0xfffffffffffffffe
        subs    x1, x1, x7
        sbcs    x2, x2, x8
        sbcs    x3, x3, x9
        sbcs    x4, x4, x0
        sbcs    x5, x5, x0
        sbc     x6, x6, x0
        stp     x1, x2, [sp, #192]
        stp     x3, x4, [sp, #208]
        stp     x5, x6, [sp, #224]
Lp384_jscalarmul_inv_midloop:
        mov     x1, x22
        ldr     x2, [sp]
        ldr     x3, [sp, #64]
        and     x4, x2, #0xfffff
        orr     x4, x4, #0xfffffe0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        asr     x5, x5, #1
        add     x8, x4, #0x100, lsl #12
        sbfx    x8, x8, #21, #21
        mov     x11, #0x100000
        add     x11, x11, x11, lsl #21
        add     x9, x4, x11
        asr     x9, x9, #42
        add     x10, x5, #0x100, lsl #12
        sbfx    x10, x10, #21, #21
        add     x11, x5, x11
        asr     x11, x11, #42
        mul     x6, x8, x2
        mul     x7, x9, x3
        mul     x2, x10, x2
        mul     x3, x11, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        and     x4, x2, #0xfffff
        orr     x4, x4, #0xfffffe0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        asr     x5, x5, #1
        add     x12, x4, #0x100, lsl #12
        sbfx    x12, x12, #21, #21
        mov     x15, #0x100000
        add     x15, x15, x15, lsl #21
        add     x13, x4, x15
        asr     x13, x13, #42
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #21, #21
        add     x15, x5, x15
        asr     x15, x15, #42
        mul     x6, x12, x2
        mul     x7, x13, x3
        mul     x2, x14, x2
        mul     x3, x15, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        and     x4, x2, #0xfffff
        orr     x4, x4, #0xfffffe0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        mul     x2, x12, x8
        mul     x3, x12, x9
        mul     x6, x14, x8
        mul     x7, x14, x9
        madd    x8, x13, x10, x2
        madd    x9, x13, x11, x3
        madd    x16, x15, x10, x6
        madd    x17, x15, x11, x7
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        tst     x5, #0x2
        asr     x5, x5, #1
        csel    x6, x4, xzr, ne
        ccmp    x1, xzr, #0x8, ne
        cneg    x1, x1, ge
        cneg    x6, x6, ge
        csel    x4, x5, x4, ge
        add     x5, x5, x6
        add     x1, x1, #0x2
        asr     x5, x5, #1
        add     x12, x4, #0x100, lsl #12
        sbfx    x12, x12, #22, #21
        mov     x15, #0x100000
        add     x15, x15, x15, lsl #21
        add     x13, x4, x15
        asr     x13, x13, #43
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #22, #21
        add     x15, x5, x15
        asr     x15, x15, #43
        mneg    x2, x12, x8
        mneg    x3, x12, x9
        mneg    x4, x14, x8
        mneg    x5, x14, x9
        msub    x10, x13, x16, x2
        msub    x11, x13, x17, x3
        msub    x12, x15, x16, x4
        msub    x13, x15, x17, x5
        mov     x22, x1
        subs    x21, x21, #1
        bne     Lp384_jscalarmul_inv_loop
        ldr     x0, [sp]
        ldr     x1, [sp, #64]
        mul     x0, x0, x10
        madd    x1, x1, x11, x0
        asr     x0, x1, #63
        cmp     x10, xzr
        csetm   x14, mi
        cneg    x10, x10, mi
        eor     x14, x14, x0
        cmp     x11, xzr
        csetm   x15, mi
        cneg    x11, x11, mi
        eor     x15, x15, x0
        cmp     x12, xzr
        csetm   x16, mi
        cneg    x12, x12, mi
        eor     x16, x16, x0
        cmp     x13, xzr
        csetm   x17, mi
        cneg    x13, x13, mi
        eor     x17, x17, x0
        and     x0, x10, x14
        and     x1, x11, x15
        add     x9, x0, x1
        ldr     x7, [sp, #128]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #192]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #128]
        adc     x2, x2, x1
        ldr     x7, [sp, #136]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #200]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #136]
        adc     x6, x6, x1
        ldr     x7, [sp, #144]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #208]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #144]
        adc     x5, x5, x1
        ldr     x7, [sp, #152]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [sp, #216]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        str     x5, [sp, #152]
        adc     x3, x3, x1
        ldr     x7, [sp, #160]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [sp, #224]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x3, x3, x0
        str     x3, [sp, #160]
        adc     x4, x4, x1
        ldr     x7, [sp, #168]
        eor     x1, x7, x14
        and     x2, x14, x10
        neg     x2, x2
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, x2, x1
        ldr     x8, [sp, #232]
        eor     x1, x8, x15
        and     x0, x15, x11
        sub     x2, x2, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #168]
        adc     x2, x2, x1
        str     x2, [sp, #176]
        ldp     x10, x0, [sp, #128]
        ldp     x1, x2, [sp, #144]
        ldp     x3, x4, [sp, #160]
        ldr     x5, [sp, #176]
        mov     x7, #0xe000000000000000
        adds    x10, x10, x7
        mov     x8, #0x000000001fffffff
        adcs    x0, x0, x8
        mov     x9, #0xffffffffe0000000
        bic     x9, x9, #0x2000000000000000
        adcs    x1, x1, x9
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        mov     x7, #0x1fffffffffffffff
        adc     x5, x5, x7
        add     x10, x10, x10, lsl #32
        mov     x7, #0xffffffff00000001
        umulh   x7, x7, x10
        mov     x8, #0x00000000ffffffff
        mul     x9, x8, x10
        umulh   x8, x8, x10
        adds    x7, x7, x9
        adcs    x8, x8, x10
        cset    x9, cs
        adds    x5, x5, x10
        cset    x10, cs
        subs    x0, x0, x7
        sbcs    x1, x1, x8
        sbcs    x2, x2, x9
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x10, x10, xzr
        neg     x10, x10
        and     x7, x10, #0x00000000ffffffff
        and     x8, x10, #0xffffffff00000000
        and     x9, x10, #0xfffffffffffffffe
        subs    x0, x0, x7
        sbcs    x1, x1, x8
        sbcs    x2, x2, x9
        sbcs    x3, x3, x10
        sbcs    x4, x4, x10
        sbc     x5, x5, x10
        mov     x10, #0x00000000ffffffff
        subs    x10, x0, x10
        mov     x11, #0xffffffff00000000
        sbcs    x11, x1, x11
        mov     x12, #0xfffffffffffffffe
        sbcs    x12, x2, x12
        mov     x15, #0xffffffffffffffff
        sbcs    x13, x3, x15
        sbcs    x14, x4, x15
        sbcs    x15, x5, x15
        csel    x0, x0, x10, cc
        csel    x1, x1, x11, cc
        csel    x2, x2, x12, cc
        csel    x3, x3, x13, cc
        csel    x4, x4, x14, cc
        csel    x5, x5, x15, cc
        stp     x0, x1, [x20]
        stp     x2, x3, [x20, #16]
        stp     x4, x5, [x20, #32]
        CFI_INC_SP(256)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_bignum_inv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_bignum_mul_p384)

Lp384_jscalarmul_bignum_mul_p384:
        CFI_START
        CFI_PUSH2N(x19,x20,64)
        CFI_STACKSAVE2X(x21,x22,16,24)
        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldp     x9, x10, [x2]
        ldp     x11, x12, [x2, #16]
        ldp     x13, x14, [x2, #32]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q0, [x1]
        umulh   x14, x4, x8
        ldr     q1, [x2]
        umulh   x15, x5, x9
        uzp2    v2.4s, v1.4s, v0.4s
        adds    x11, x13, x11
        xtn     v3.2s, v0.2d
        adcs    x12, x14, x12
        xtn     v4.2s, v1.2d
        adc     x13, x15, xzr
        rev64   v1.4s, v1.4s
        adds    x14, x11, x10
        umull   v5.2d, v3.2s, v4.2s
        adcs    x15, x12, x11
        umull   v6.2d, v3.2s, v2.2s
        adcs    x16, x13, x12
        uzp2    v7.4s, v0.4s, v0.4s
        adc     x17, x13, xzr
        mul     v0.4s, v1.4s, v0.4s
        adds    x15, x15, x10
        movi    v1.2d, #0x000000ffffffff
        adcs    x11, x16, x11
        usra    v6.2d, v5.2d, #32
        adcs    x12, x17, x12
        umull   v2.2d, v7.2s, v2.2s
        adc     x13, x13, xzr
        uaddlp  v0.2d, v0.4s
        subs    x16, x3, x4
        and     v1.16b, v6.16b, v1.16b
        cneg    x16, x16, cc
        umlal   v1.2d, v7.2s, v4.2s
        csetm   x17, cc
        shl     v0.2d, v0.2d, #32
        subs    x19, x8, x7
        usra    v2.2d, v6.2d, #32
        cneg    x19, x19, cc
        umlal   v0.2d, v3.2s, v4.2s
        mul     x20, x16, x19
        usra    v2.2d, v1.2d, #32
        umulh   x16, x16, x19
        ldr     q1, [x1, #16]
        cinv    x17, x17, cc
        ldr     q3, [x2, #16]
        eor     x16, x16, x17
        uzp2    v4.4s, v3.4s, v1.4s
        eor     x19, x20, x17
        xtn     v5.2s, v1.2d
        cmn     x17, #1
        xtn     v6.2s, v3.2d
        adcs    x14, x14, x19
        rev64   v3.4s, v3.4s
        adcs    x15, x15, x16
        umull   v7.2d, v5.2s, v6.2s
        adcs    x11, x11, x17
        umull   v16.2d, v5.2s, v4.2s
        adcs    x12, x12, x17
        uzp2    v17.4s, v1.4s, v1.4s
        adc     x13, x13, x17
        mul     v1.4s, v3.4s, v1.4s
        subs    x3, x3, x5
        movi    v3.2d, #0x000000ffffffff
        cneg    x3, x3, cc
        usra    v16.2d, v7.2d, #32
        csetm   x16, cc
        umull   v4.2d, v17.2s, v4.2s
        subs    x7, x9, x7
        uaddlp  v1.2d, v1.4s
        cneg    x7, x7, cc
        and     v3.16b, v16.16b, v3.16b
        mul     x17, x3, x7
        umlal   v3.2d, v17.2s, v6.2s
        umulh   x3, x3, x7
        shl     v1.2d, v1.2d, #32
        cinv    x7, x16, cc
        usra    v4.2d, v16.2d, #32
        eor     x3, x3, x7
        umlal   v1.2d, v5.2s, v6.2s
        eor     x16, x17, x7
        usra    v4.2d, v3.2d, #32
        cmn     x7, #1
        ldr     q3, [x1, #32]
        adcs    x15, x15, x16
        ldr     q5, [x2, #32]
        adcs    x3, x11, x3
        uzp2    v6.4s, v5.4s, v3.4s
        adcs    x11, x12, x7
        xtn     v7.2s, v3.2d
        adc     x7, x13, x7
        xtn     v16.2s, v5.2d
        subs    x4, x4, x5
        rev64   v5.4s, v5.4s
        cneg    x4, x4, cc
        umull   v17.2d, v7.2s, v16.2s
        csetm   x5, cc
        umull   v18.2d, v7.2s, v6.2s
        subs    x8, x9, x8
        uzp2    v19.4s, v3.4s, v3.4s
        cneg    x8, x8, cc
        mul     v3.4s, v5.4s, v3.4s
        mul     x9, x4, x8
        movi    v5.2d, #0x000000ffffffff
        umulh   x4, x4, x8
        usra    v18.2d, v17.2d, #32
        cinv    x5, x5, cc
        umull   v6.2d, v19.2s, v6.2s
        eor     x4, x4, x5
        uaddlp  v3.2d, v3.4s
        eor     x8, x9, x5
        and     v5.16b, v18.16b, v5.16b
        cmn     x5, #1
        umlal   v5.2d, v19.2s, v16.2s
        adcs    x3, x3, x8
        shl     v3.2d, v3.2d, #32
        adcs    x4, x11, x4
        usra    v6.2d, v18.2d, #32
        adc     x5, x7, x5
        umlal   v3.2d, v7.2s, v16.2s
        mov     x7, v0.d[0]
        usra    v6.2d, v5.2d, #32
        mov     x8, v2.d[0]
        mov     x9, v0.d[1]
        mov     x11, v2.d[1]
        mov     x12, v1.d[0]
        mov     x13, v4.d[0]
        adds    x8, x8, x9
        adcs    x9, x11, x12
        adc     x11, x13, xzr
        adds    x12, x8, x7
        adcs    x13, x9, x8
        adcs    x16, x11, x9
        adc     x17, x11, xzr
        adds    x13, x13, x7
        adcs    x8, x16, x8
        adcs    x9, x17, x9
        adc     x11, x11, xzr
        ldp     x16, x17, [x1]
        ldp     x19, x20, [x2]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x12, x12, x19
        adcs    x13, x13, x16
        adcs    x8, x8, x17
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldr     x16, [x1]
        ldr     x17, [x1, #16]
        ldr     x19, [x2]
        ldr     x20, [x2, #16]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x13, x13, x19
        adcs    x8, x8, x16
        adcs    x9, x9, x17
        adc     x11, x11, x17
        ldp     x16, x17, [x1, #8]
        ldp     x19, x20, [x2, #8]
        subs    x16, x16, x17
        cneg    x16, x16, cc
        csetm   x17, cc
        subs    x19, x20, x19
        cneg    x19, x19, cc
        mul     x20, x16, x19
        umulh   x16, x16, x19
        cinv    x17, x17, cc
        eor     x16, x16, x17
        eor     x19, x20, x17
        cmn     x17, #1
        adcs    x8, x8, x19
        adcs    x9, x9, x16
        adc     x11, x11, x17
        stp     x7, x12, [sp, #32]
        str     x13, [sp, #48]
        adds    x7, x7, x8
        adcs    x12, x12, x9
        adcs    x13, x13, x11
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x11, x11, xzr
        adc     x16, xzr, xzr
        cmn     x6, #1
        eor     x10, x10, x6
        eor     x14, x14, x6
        eor     x15, x15, x6
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        adcs    x7, x7, x10
        adcs    x10, x12, x14
        adcs    x12, x13, x15
        adcs    x3, x8, x3
        adcs    x4, x9, x4
        adcs    x5, x11, x5
        adcs    x8, x16, x6
        adc     x6, xzr, x6
        mov     x9, v1.d[1]
        mov     x11, v4.d[1]
        mov     x13, v3.d[0]
        mov     x14, v6.d[0]
        mov     x15, v3.d[1]
        mov     x16, v6.d[1]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [x1, #24]
        ldp     x20, x21, [x2, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [x1, #24]
        ldr     x19, [x1, #40]
        ldr     x20, [x2, #24]
        ldr     x21, [x2, #40]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [x1, #32]
        ldp     x2, x19, [x2, #32]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [x0]
        stp     x3, x2, [x0, #16]
        stp     x4, x5, [x0, #32]
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_bignum_mul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
