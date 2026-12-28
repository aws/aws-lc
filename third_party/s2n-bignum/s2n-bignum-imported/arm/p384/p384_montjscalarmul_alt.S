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
// Input and output points are assumed to be in Jacobian form with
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
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point
// ----------------------------------------------------------------------------


#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjscalarmul_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjscalarmul_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjscalarmul_alt)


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

S2N_BN_SYMBOL(p384_montjscalarmul_alt):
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
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, tab+JACSIZE*2
        add     x1, tab+JACSIZE*1
        add     x2, tab
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjadd)

        add     x0, tab+JACSIZE*3
        add     x1, tab+JACSIZE*1
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, tab+JACSIZE*4
        add     x1, tab+JACSIZE*3
        add     x2, tab
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjadd)

        add     x0, tab+JACSIZE*5
        add     x1, tab+JACSIZE*2
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, tab+JACSIZE*6
        add     x1, tab+JACSIZE*5
        add     x2, tab
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjadd)

        add     x0, tab+JACSIZE*7
        add     x1, tab+JACSIZE*3
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, tab+JACSIZE*8
        add     x1, tab+JACSIZE*7
        add     x2, tab
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjadd)

        add     x0, tab+JACSIZE*9
        add     x1, tab+JACSIZE*4
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, tab+JACSIZE*10
        add     x1, tab+JACSIZE*9
        add     x2, tab
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjadd)

        add     x0, tab+JACSIZE*11
        add     x1, tab+JACSIZE*5
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, tab+JACSIZE*12
        add     x1, tab+JACSIZE*11
        add     x2, tab
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjadd)

        add     x0, tab+JACSIZE*13
        add     x1, tab+JACSIZE*6
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, tab+JACSIZE*14
        add     x1, tab+JACSIZE*13
        add     x2, tab
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjadd)

        add     x0, tab+JACSIZE*15
        add     x1, tab+JACSIZE*7
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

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
// (Montgomery multiplications modulo p_384 throughout).

        add     x0, prodz
        add     x1, tabz
        add     x2, tabz+JACSIZE*1
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*1
        add     x1, prodz
        add     x2, tabz+JACSIZE*2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*2
        add     x1, prodz+NUMSIZE*1
        add     x2, tabz+JACSIZE*3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*3
        add     x1, prodz+NUMSIZE*2
        add     x2, tabz+JACSIZE*4
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*4
        add     x1, prodz+NUMSIZE*3
        add     x2, tabz+JACSIZE*5
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*5
        add     x1, prodz+NUMSIZE*4
        add     x2, tabz+JACSIZE*6
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*6
        add     x1, prodz+NUMSIZE*5
        add     x2, tabz+JACSIZE*7
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*7
        add     x1, prodz+NUMSIZE*6
        add     x2, tabz+JACSIZE*8
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*8
        add     x1, prodz+NUMSIZE*7
        add     x2, tabz+JACSIZE*9
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*9
        add     x1, prodz+NUMSIZE*8
        add     x2, tabz+JACSIZE*10
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*10
        add     x1, prodz+NUMSIZE*9
        add     x2, tabz+JACSIZE*11
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*11
        add     x1, prodz+NUMSIZE*10
        add     x2, tabz+JACSIZE*12
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*12
        add     x1, prodz+NUMSIZE*11
        add     x2, tabz+JACSIZE*13
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*13
        add     x1, prodz+NUMSIZE*12
        add     x2, tabz+JACSIZE*14
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, prodz+NUMSIZE*14
        add     x1, prodz+NUMSIZE*13
        add     x2, tabz+JACSIZE*15
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Invert the full product

        add     x0, invp
        add     x1, prodz+NUMSIZE*14
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montinv_p384)

// Now for k = 15, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert tab[k] in place, x := x / z_k^2, y := y / z_k^3.
// Finally convert tab[0] the same way using invp = 1 / z_0.

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*13
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*15
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[15]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*15
        add     x1, tab+JACSIZE*15
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*15
        add     x1, taby+JACSIZE*15
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*12
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*14
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[14]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*14
        add     x1, tab+JACSIZE*14
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*14
        add     x1, taby+JACSIZE*14
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*11
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*13
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[13]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*13
        add     x1, tab+JACSIZE*13
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*13
        add     x1, taby+JACSIZE*13
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*10
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*12
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[12]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*12
        add     x1, tab+JACSIZE*12
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*12
        add     x1, taby+JACSIZE*12
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*9
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*11
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[11]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*11
        add     x1, tab+JACSIZE*11
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*11
        add     x1, taby+JACSIZE*11
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*8
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*10
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[10]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*10
        add     x1, tab+JACSIZE*10
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*10
        add     x1, taby+JACSIZE*10
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*7
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*9
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[9]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*9
        add     x1, tab+JACSIZE*9
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*9
        add     x1, taby+JACSIZE*9
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*6
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*8
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[8]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*8
        add     x1, tab+JACSIZE*8
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*8
        add     x1, taby+JACSIZE*8
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*5
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*7
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[7]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*7
        add     x1, tab+JACSIZE*7
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*7
        add     x1, taby+JACSIZE*7
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*4
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*6
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[6]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*6
        add     x1, tab+JACSIZE*6
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*6
        add     x1, taby+JACSIZE*6
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*5
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[5]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*5
        add     x1, tab+JACSIZE*5
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*5
        add     x1, taby+JACSIZE*5
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*4
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[4]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*4
        add     x1, tab+JACSIZE*4
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*4
        add     x1, taby+JACSIZE*4
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*1
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[3]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*3
        add     x1, tab+JACSIZE*3
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*3
        add     x1, taby+JACSIZE*3
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, prodz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[2]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*2
        add     x1, tab+JACSIZE*2
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*2
        add     x1, taby+JACSIZE*2
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz
        add     x1, invp
        add     x2, tabz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invp
        add     x1, invp
        add     x2, tabz+JACSIZE*1
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[1]

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab+JACSIZE*1
        add     x1, tab+JACSIZE*1
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby+JACSIZE*1
        add     x1, taby+JACSIZE*1
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[0]

        add     x0, invz2
        add     x1, invp
        add     x2, invp
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, invz3
        add     x1, invz2
        add     x2, invp
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, tab
        add     x1, tab
        add     x2, invz2
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        add     x0, taby
        add     x1, taby
        add     x2, invz3
        CFI_BL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        mov     j, #380

// Main loop over size-5 bitfields: double 5 times then add signed digit
// At each stage we shift the scalar left by 5 bits so we can simply pick
// the top 5 bits as the bitfield, saving some fiddle over indexing.

Lp384_montjscalarmul_alt_mainloop:
        sub     j, j, #5

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjdouble)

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
        CFI_BL(Lp384_montjscalarmul_alt_p384_montjmixadd)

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

        cbnz    j, Lp384_montjscalarmul_alt_mainloop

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

S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmul_alt)

// Local copies of subroutines, complete clones at the moment

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjadd)

Lp384_montjscalarmul_alt_p384_montjadd:
        CFI_START
        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,336,344)
        CFI_STACKSAVE2X(x21,x22,352,360)
        CFI_STACKSAVE2X(x23,x24,368,376)
        CFI_STACKSAVE2X(x25,x26,384,392)
        CFI_STACKSAVE2X(x27,x28,400,408)
        CFI_STACKSAVE2X(x29,x30,416,424)
        mov     x29, x1
        mov     x30, x2
        ldp     x3, x4, [x29, #96]
        ldp     x5, x6, [x29, #112]
        ldp     x1, x7, [x29, #128]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [x30, #96]
        ldp     x5, x6, [x30, #112]
        ldp     x1, x7, [x30, #128]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #240]
        stp     x4, x1, [sp, #256]
        stp     x5, x6, [sp, #272]
        ldp     x3, x4, [x30, #96]
        ldr     x5, [x29, #48]
        ldr     x6, [x29, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x30, #112]
        ldp     x1, x11, [x30, #128]
        ldr     x12, [x29, #64]
        ldr     x13, [x29, #72]
        ldr     x14, [x29, #80]
        ldr     x2, [x29, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #288]
        stp     x4, x5, [sp, #304]
        stp     x1, x2, [sp, #320]
        ldp     x3, x4, [x29, #96]
        ldr     x5, [x30, #48]
        ldr     x6, [x30, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x29, #112]
        ldp     x1, x11, [x29, #128]
        ldr     x12, [x30, #64]
        ldr     x13, [x30, #72]
        ldr     x14, [x30, #80]
        ldr     x2, [x30, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        stp     x1, x2, [sp, #80]
        ldp     x3, x4, [sp]
        ldr     x5, [x30]
        ldr     x6, [x30, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #16]
        ldp     x1, x11, [sp, #32]
        ldr     x12, [x30, #16]
        ldr     x13, [x30, #24]
        ldr     x14, [x30, #32]
        ldr     x2, [x30, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #96]
        stp     x4, x5, [sp, #112]
        stp     x1, x2, [sp, #128]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [x29]
        ldr     x6, [x29, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [x29, #16]
        ldr     x13, [x29, #24]
        ldr     x14, [x29, #32]
        ldr     x2, [x29, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x3, x4, [sp]
        ldr     x5, [sp, #48]
        ldr     x6, [sp, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #16]
        ldp     x1, x11, [sp, #32]
        ldr     x12, [sp, #64]
        ldr     x13, [sp, #72]
        ldr     x14, [sp, #80]
        ldr     x2, [sp, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        stp     x1, x2, [sp, #80]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [sp, #288]
        ldr     x6, [sp, #296]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [sp, #304]
        ldr     x13, [sp, #312]
        ldr     x14, [sp, #320]
        ldr     x2, [sp, #328]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #288]
        stp     x4, x5, [sp, #304]
        stp     x1, x2, [sp, #320]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [sp, #224]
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
        stp     x5, x6, [sp, #240]
        stp     x7, x8, [sp, #256]
        stp     x9, x10, [sp, #272]
        ldp     x5, x6, [sp, #48]
        ldp     x4, x3, [sp, #288]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #64]
        ldp     x4, x3, [sp, #304]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #80]
        ldp     x4, x3, [sp, #320]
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
        stp     x5, x6, [sp, #48]
        stp     x7, x8, [sp, #64]
        stp     x9, x10, [sp, #80]
        ldp     x3, x4, [sp, #240]
        ldp     x5, x6, [sp, #256]
        ldp     x1, x7, [sp, #272]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #144]
        stp     x4, x1, [sp, #160]
        stp     x5, x6, [sp, #176]
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x1, x7, [sp, #80]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [sp, #192]
        ldr     x6, [sp, #200]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [sp, #208]
        ldr     x13, [sp, #216]
        ldr     x14, [sp, #224]
        ldr     x2, [sp, #232]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [sp, #96]
        ldr     x6, [sp, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [sp, #112]
        ldr     x13, [sp, #120]
        ldr     x14, [sp, #128]
        ldr     x2, [sp, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #96]
        stp     x4, x5, [sp, #112]
        stp     x1, x2, [sp, #128]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #32]
        ldp     x4, x3, [sp, #224]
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
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [sp, #224]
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
        stp     x5, x6, [sp, #144]
        stp     x7, x8, [sp, #160]
        stp     x9, x10, [sp, #176]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [x29, #96]
        ldr     x6, [x29, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [x29, #112]
        ldr     x13, [x29, #120]
        ldr     x14, [x29, #128]
        ldr     x2, [x29, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #240]
        stp     x4, x5, [sp, #256]
        stp     x1, x2, [sp, #272]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #96]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #32]
        ldp     x4, x3, [sp, #128]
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
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        ldp     x5, x6, [sp, #192]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [sp, #32]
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
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [sp, #288]
        ldr     x6, [sp, #296]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [sp, #304]
        ldr     x13, [sp, #312]
        ldr     x14, [sp, #320]
        ldr     x2, [sp, #328]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #144]
        stp     x4, x5, [sp, #160]
        stp     x1, x2, [sp, #176]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [x30, #96]
        ldr     x6, [x30, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [x30, #112]
        ldr     x13, [x30, #120]
        ldr     x14, [x30, #128]
        ldr     x2, [x30, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #240]
        stp     x4, x5, [sp, #256]
        stp     x1, x2, [sp, #272]
        ldp     x3, x4, [sp, #48]
        ldr     x5, [sp, #192]
        ldr     x6, [sp, #200]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #64]
        ldp     x1, x11, [sp, #80]
        ldr     x12, [sp, #208]
        ldr     x13, [sp, #216]
        ldr     x14, [sp, #224]
        ldr     x2, [sp, #232]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x5, x6, [sp, #192]
        ldp     x4, x3, [sp, #144]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [sp, #160]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [sp, #176]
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
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x24, x1, [x29, #96]
        ldp     x2, x3, [x29, #112]
        ldp     x4, x5, [x29, #128]
        orr     x20, x24, x1
        orr     x21, x2, x3
        orr     x22, x4, x5
        orr     x20, x20, x21
        orr     x20, x20, x22
        cmp     x20, xzr
        cset    x20, ne
        ldp     x6, x7, [x30, #96]
        ldp     x8, x9, [x30, #112]
        ldp     x10, x11, [x30, #128]
        orr     x21, x6, x7
        orr     x22, x8, x9
        orr     x23, x10, x11
        orr     x21, x21, x22
        orr     x21, x21, x23
        cmp     x21, xzr
        cset    x21, ne
        cmp     x21, x20
        ldp     x12, x13, [sp, #240]
        csel    x12, x24, x12, lo
        csel    x13, x1, x13, lo
        csel    x12, x6, x12, hi
        csel    x13, x7, x13, hi
        ldp     x14, x15, [sp, #256]
        csel    x14, x2, x14, lo
        csel    x15, x3, x15, lo
        csel    x14, x8, x14, hi
        csel    x15, x9, x15, hi
        ldp     x16, x17, [sp, #272]
        csel    x16, x4, x16, lo
        csel    x17, x5, x17, lo
        csel    x16, x10, x16, hi
        csel    x17, x11, x17, hi
        ldp     x20, x21, [x29]
        ldp     x24, x1, [sp]
        csel    x24, x20, x24, lo
        csel    x1, x21, x1, lo
        ldp     x20, x21, [x30]
        csel    x24, x20, x24, hi
        csel    x1, x21, x1, hi
        ldp     x20, x21, [x29, #16]
        ldp     x2, x3, [sp, #16]
        csel    x2, x20, x2, lo
        csel    x3, x21, x3, lo
        ldp     x20, x21, [x30, #16]
        csel    x2, x20, x2, hi
        csel    x3, x21, x3, hi
        ldp     x20, x21, [x29, #32]
        ldp     x4, x5, [sp, #32]
        csel    x4, x20, x4, lo
        csel    x5, x21, x5, lo
        ldp     x20, x21, [x30, #32]
        csel    x4, x20, x4, hi
        csel    x5, x21, x5, hi
        ldp     x20, x21, [x29, #48]
        ldp     x6, x7, [sp, #192]
        csel    x6, x20, x6, lo
        csel    x7, x21, x7, lo
        ldp     x20, x21, [x30, #48]
        csel    x6, x20, x6, hi
        csel    x7, x21, x7, hi
        ldp     x20, x21, [x29, #64]
        ldp     x8, x9, [sp, #208]
        csel    x8, x20, x8, lo
        csel    x9, x21, x9, lo
        ldp     x20, x21, [x30, #64]
        csel    x8, x20, x8, hi
        csel    x9, x21, x9, hi
        ldp     x20, x21, [x29, #80]
        ldp     x10, x11, [sp, #224]
        csel    x10, x20, x10, lo
        csel    x11, x21, x11, lo
        ldp     x20, x21, [x30, #80]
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
        CFI_STACKLOAD2(x19,x20,336)
        CFI_STACKLOAD2(x21,x22,352)
        CFI_STACKLOAD2(x23,x24,368)
        CFI_STACKLOAD2(x25,x26,384)
        CFI_STACKLOAD2(x27,x28,400)
        CFI_STACKLOAD2(x29,x30,416)
        CFI_INC_SP(432)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjdouble)

Lp384_montjscalarmul_alt_p384_montjdouble:
        CFI_START
        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,336,344)
        CFI_STACKSAVE2X(x21,x22,352,360)
        CFI_STACKSAVE2X(x23,x24,368,376)
        CFI_STACKSAVE2X(x25,x26,384,392)
        CFI_STACKSAVE2X(x27,x28,400,408)
        CFI_STACKSAVE2X(x29,x30,416,424)
        mov     x29, x0
        mov     x30, x1
        ldp     x3, x4, [x30, #96]
        ldp     x5, x6, [x30, #112]
        ldp     x1, x7, [x30, #128]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x5, x6, [x30, #48]
        ldp     x4, x3, [x30, #96]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x30, #64]
        ldp     x4, x3, [x30, #112]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x30, #80]
        ldp     x4, x3, [x30, #128]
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
        stp     x5, x6, [sp, #48]
        stp     x7, x8, [sp, #64]
        stp     x9, x10, [sp, #80]
        ldp     x5, x6, [x30]
        ldp     x4, x3, [sp]
        adds    x5, x5, x4
        adcs    x6, x6, x3
        ldp     x7, x8, [x30, #16]
        ldp     x4, x3, [sp, #16]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldp     x9, x10, [x30, #32]
        ldp     x4, x3, [sp, #32]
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
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        stp     x9, x10, [sp, #128]
        ldp     x5, x6, [x30]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x30, #16]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [x30, #32]
        ldp     x4, x3, [sp, #32]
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
        stp     x5, x6, [sp, #144]
        stp     x7, x8, [sp, #160]
        stp     x9, x10, [sp, #176]
        ldp     x3, x4, [x30, #48]
        ldp     x5, x6, [x30, #64]
        ldp     x1, x7, [x30, #80]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #192]
        stp     x4, x1, [sp, #208]
        stp     x5, x6, [sp, #224]
        ldp     x3, x4, [sp, #96]
        ldr     x5, [sp, #144]
        ldr     x6, [sp, #152]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #112]
        ldp     x1, x11, [sp, #128]
        ldr     x12, [sp, #160]
        ldr     x13, [sp, #168]
        ldr     x14, [sp, #176]
        ldr     x2, [sp, #184]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #240]
        stp     x4, x5, [sp, #256]
        stp     x1, x2, [sp, #272]
        ldp     x3, x4, [x30]
        ldr     x5, [sp, #192]
        ldr     x6, [sp, #200]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x30, #16]
        ldp     x1, x11, [x30, #32]
        ldr     x12, [sp, #208]
        ldr     x13, [sp, #216]
        ldr     x14, [sp, #224]
        ldr     x2, [sp, #232]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #144]
        stp     x4, x5, [sp, #160]
        stp     x1, x2, [sp, #176]
        ldp     x3, x4, [sp, #240]
        ldp     x5, x6, [sp, #256]
        ldp     x1, x7, [sp, #272]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #96]
        stp     x4, x1, [sp, #112]
        stp     x5, x6, [sp, #128]
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x1, x7, [sp, #80]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #288]
        stp     x4, x1, [sp, #304]
        stp     x5, x6, [sp, #320]
        ldp     x0, x1, [sp, #96]
        mov     x6, #0x00000000ffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #112]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #128]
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
        ldp     x8, x9, [sp, #144]
        ldp     x10, x11, [sp, #160]
        ldp     x12, x13, [sp, #176]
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
        stp     x0, x1, [sp, #48]
        stp     x2, x3, [sp, #64]
        stp     x4, x5, [sp, #80]
        ldp     x5, x6, [sp, #288]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #304]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #320]
        ldp     x4, x3, [sp, #32]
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
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        stp     x9, x10, [sp, #128]
        ldp     x3, x4, [sp, #192]
        ldp     x5, x6, [sp, #208]
        ldp     x1, x7, [sp, #224]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [sp, #48]
        ldr     x5, [sp, #240]
        ldr     x6, [sp, #248]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #64]
        ldp     x1, x11, [sp, #80]
        ldr     x12, [sp, #256]
        ldr     x13, [sp, #264]
        ldr     x14, [sp, #272]
        ldr     x2, [sp, #280]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #288]
        stp     x4, x5, [sp, #304]
        stp     x1, x2, [sp, #320]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [sp, #224]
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
        stp     x5, x6, [x29, #96]
        stp     x7, x8, [x29, #112]
        stp     x9, x10, [x29, #128]
        ldp     x1, x2, [sp, #144]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        lsl     x0, x1, #2
        ldp     x7, x8, [sp, #48]
        subs    x0, x0, x7
        extr    x1, x2, x1, #62
        sbcs    x1, x1, x8
        ldp     x7, x8, [sp, #64]
        extr    x2, x3, x2, #62
        sbcs    x2, x2, x7
        extr    x3, x4, x3, #62
        sbcs    x3, x3, x8
        extr    x4, x5, x4, #62
        ldp     x7, x8, [sp, #80]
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
        stp     x0, x1, [x29]
        stp     x2, x3, [x29, #16]
        stp     x4, x5, [x29, #32]
        ldp     x0, x1, [sp]
        mov     x6, #0x00000000ffffffff
        subs    x6, x6, x0
        mov     x7, #0xffffffff00000000
        sbcs    x7, x7, x1
        ldp     x0, x1, [sp, #16]
        mov     x8, #0xfffffffffffffffe
        sbcs    x8, x8, x0
        mov     x13, #0xffffffffffffffff
        sbcs    x9, x13, x1
        ldp     x0, x1, [sp, #32]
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
        ldp     x8, x9, [sp, #288]
        ldp     x10, x11, [sp, #304]
        ldp     x12, x13, [sp, #320]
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
        stp     x0, x1, [x29, #48]
        stp     x2, x3, [x29, #64]
        stp     x4, x5, [x29, #80]
        CFI_STACKLOAD2(x19,x20,336)
        CFI_STACKLOAD2(x21,x22,352)
        CFI_STACKLOAD2(x23,x24,368)
        CFI_STACKLOAD2(x25,x26,384)
        CFI_STACKLOAD2(x27,x28,400)
        CFI_STACKLOAD2(x29,x30,416)
        CFI_INC_SP(432)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjmixadd)

Lp384_montjscalarmul_alt_p384_montjmixadd:
        CFI_START
        CFI_DEC_SP(384)
        CFI_STACKSAVE2X(x19,x20,288,296)
        CFI_STACKSAVE2X(x21,x22,304,312)
        CFI_STACKSAVE2X(x23,x24,320,328)
        CFI_STACKSAVE2X(x25,x26,336,344)
        CFI_STACKSAVE2X(x27,x28,352,360)
        CFI_STACKSAVE2X(x29,x30,368,376)
        mov     x29, x1
        mov     x30, x2
        ldp     x3, x4, [x29, #96]
        ldp     x5, x6, [x29, #112]
        ldp     x1, x7, [x29, #128]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [x29, #96]
        ldr     x5, [x30, #48]
        ldr     x6, [x30, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x29, #112]
        ldp     x1, x11, [x29, #128]
        ldr     x12, [x30, #64]
        ldr     x13, [x30, #72]
        ldr     x14, [x30, #80]
        ldr     x2, [x30, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        stp     x1, x2, [sp, #80]
        ldp     x3, x4, [sp]
        ldr     x5, [x30]
        ldr     x6, [x30, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #16]
        ldp     x1, x11, [sp, #32]
        ldr     x12, [x30, #16]
        ldr     x13, [x30, #24]
        ldr     x14, [x30, #32]
        ldr     x2, [x30, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #96]
        stp     x4, x5, [sp, #112]
        stp     x1, x2, [sp, #128]
        ldp     x3, x4, [sp]
        ldr     x5, [sp, #48]
        ldr     x6, [sp, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #16]
        ldp     x1, x11, [sp, #32]
        ldr     x12, [sp, #64]
        ldr     x13, [sp, #72]
        ldr     x14, [sp, #80]
        ldr     x2, [sp, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        stp     x1, x2, [sp, #80]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [x29]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [x29, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [x29, #32]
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
        stp     x5, x6, [sp, #240]
        stp     x7, x8, [sp, #256]
        stp     x9, x10, [sp, #272]
        ldp     x5, x6, [sp, #48]
        ldp     x4, x3, [x29, #48]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #64]
        ldp     x4, x3, [x29, #64]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #80]
        ldp     x4, x3, [x29, #80]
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
        stp     x5, x6, [sp, #48]
        stp     x7, x8, [sp, #64]
        stp     x9, x10, [sp, #80]
        ldp     x3, x4, [sp, #240]
        ldp     x5, x6, [sp, #256]
        ldp     x1, x7, [sp, #272]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp, #144]
        stp     x4, x1, [sp, #160]
        stp     x5, x6, [sp, #176]
        ldp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x1, x7, [sp, #80]
        mov     x8, #0xffffffff
        mov     x9, #1
        mul     x10, x3, x4
        mul     x11, x3, x3
        umulh   x12, x3, x4
        umulh   x13, x3, x3
        mul     x14, x3, x5
        umulh   x15, x3, x5
        lsl     x16, x11, #32
        adds    x12, x14, x12
        mul     x14, x3, x6
        adcs    x14, x14, x15
        mul     x15, x3, x1
        umulh   x17, x3, x6
        adcs    x15, x15, x17
        mul     x17, x3, x7
        umulh   x19, x3, x1
        adcs    x17, x17, x19
        umulh   x3, x3, x7
        adc     x3, x3, xzr
        mul     x19, x4, x5
        adds    x14, x14, x19
        mul     x19, x4, x6
        adcs    x15, x15, x19
        mul     x19, x4, x1
        adcs    x17, x17, x19
        mul     x19, x4, x7
        adcs    x3, x3, x19
        adc     x19, xzr, xzr
        umulh   x20, x4, x5
        adds    x15, x15, x20
        umulh   x20, x4, x6
        adcs    x17, x17, x20
        umulh   x20, x4, x1
        adcs    x3, x3, x20
        umulh   x20, x4, x7
        adc     x19, x19, x20
        mul     x20, x5, x6
        adds    x17, x17, x20
        mul     x20, x5, x1
        adcs    x3, x3, x20
        mul     x20, x5, x7
        adcs    x19, x19, x20
        adc     x20, xzr, xzr
        umulh   x21, x5, x6
        adds    x3, x3, x21
        umulh   x21, x5, x1
        adcs    x19, x19, x21
        umulh   x21, x5, x7
        adc     x20, x20, x21
        mul     x21, x6, x1
        adds    x19, x19, x21
        mul     x21, x6, x7
        adcs    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x6, x1
        adds    x20, x20, x22
        umulh   x22, x6, x7
        adc     x21, x21, x22
        mul     x22, x1, x7
        adds    x21, x21, x22
        adc     x22, xzr, xzr
        adds    x10, x10, x10
        adcs    x12, x12, x12
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x17, x17, x17
        adcs    x3, x3, x3
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        umulh   x23, x1, x7
        add     x22, x22, x23
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x4, x4
        adds    x11, x11, x16
        lsr     x25, x11, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x4
        adds    x10, x10, x13
        adcs    x12, x12, x24
        adcs    x4, x14, x4
        mul     x13, x5, x5
        adcs    x13, x15, x13
        umulh   x5, x5, x5
        adcs    x5, x17, x5
        mul     x14, x6, x6
        adcs    x3, x3, x14
        umulh   x6, x6, x6
        adcs    x6, x19, x6
        mul     x14, x1, x1
        adcs    x14, x20, x14
        umulh   x1, x1, x1
        adcs    x1, x21, x1
        mul     x15, x7, x7
        adcs    x15, x22, x15
        umulh   x7, x7, x7
        adc     x7, x23, x7
        sub     x17, x10, x16
        add     x17, x17, x26
        subs    x16, x16, x26
        sbc     x19, x25, xzr
        lsl     x20, x17, #32
        adds    x19, x19, x11
        adc     x21, xzr, xzr
        cmp     x10, x16
        sbcs    x10, x12, x19
        sbcs    x4, x4, x21
        cset    x12, lo
        adds    x16, x17, x20
        lsr     x17, x16, #32
        cinc    x19, x17, cs
        sub     x21, x10, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x16
        adc     x12, x12, xzr
        cmp     x10, x19
        sbcs    x4, x4, x17
        sbcs    x10, x13, x12
        cset    x12, lo
        adds    x13, x21, x20
        lsr     x17, x13, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x13
        adc     x12, x12, xzr
        cmp     x4, x19
        sbcs    x4, x10, x17
        sbcs    x5, x5, x12
        cset    x10, lo
        adds    x12, x21, x20
        lsr     x17, x12, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x12
        adc     x10, x10, xzr
        cmp     x4, x19
        sbcs    x4, x5, x17
        sbcs    x3, x3, x10
        cset    x5, lo
        adds    x10, x21, x20
        lsr     x17, x10, #32
        cinc    x19, x17, cs
        sub     x21, x4, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        lsl     x20, x21, #32
        adds    x17, x17, x10
        adc     x5, x5, xzr
        cmp     x4, x19
        sbcs    x3, x3, x17
        sbcs    x4, x6, x5
        cset    x5, lo
        adds    x6, x21, x20
        lsr     x17, x6, #32
        cinc    x19, x17, cs
        sub     x21, x3, x20
        add     x21, x21, x19
        subs    x19, x20, x19
        sbc     x17, x17, xzr
        adds    x17, x17, x6
        adc     x5, x5, xzr
        cmp     x3, x19
        sbcs    x3, x4, x17
        sbcs    x4, x14, x5
        sbcs    x1, x1, xzr
        sbcs    x5, x15, xzr
        sbcs    x7, x7, xzr
        sbc     x14, xzr, xzr
        adds    x11, x21, x11
        adcs    x3, x3, x16
        adcs    x4, x4, x13
        adcs    x1, x1, x12
        adcs    x5, x5, x10
        adcs    x6, x7, x6
        adc     x7, x14, xzr
        subs    x10, x11, x8
        adcs    x8, x3, x8
        adcs    x9, x4, x9
        adcs    x12, x1, xzr
        adcs    x13, x5, xzr
        adcs    x14, x6, xzr
        sbcs    xzr, x7, xzr
        csel    x7, x11, x10, lo
        csel    x3, x3, x8, lo
        csel    x4, x4, x9, lo
        csel    x1, x1, x12, lo
        csel    x5, x5, x13, lo
        csel    x6, x6, x14, lo
        stp     x7, x3, [sp]
        stp     x4, x1, [sp, #16]
        stp     x5, x6, [sp, #32]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [x29]
        ldr     x6, [x29, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [x29, #16]
        ldr     x13, [x29, #24]
        ldr     x14, [x29, #32]
        ldr     x2, [x29, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [sp, #96]
        ldr     x6, [sp, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [sp, #112]
        ldr     x13, [sp, #120]
        ldr     x14, [sp, #128]
        ldr     x2, [sp, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #96]
        stp     x4, x5, [sp, #112]
        stp     x1, x2, [sp, #128]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #32]
        ldp     x4, x3, [sp, #224]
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
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        ldp     x5, x6, [sp, #96]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #112]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #128]
        ldp     x4, x3, [sp, #224]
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
        stp     x5, x6, [sp, #144]
        stp     x7, x8, [sp, #160]
        stp     x9, x10, [sp, #176]
        ldp     x3, x4, [sp, #240]
        ldr     x5, [x29, #96]
        ldr     x6, [x29, #104]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #256]
        ldp     x1, x11, [sp, #272]
        ldr     x12, [x29, #112]
        ldr     x13, [x29, #120]
        ldr     x14, [x29, #128]
        ldr     x2, [x29, #136]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #240]
        stp     x4, x5, [sp, #256]
        stp     x1, x2, [sp, #272]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #96]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #32]
        ldp     x4, x3, [sp, #128]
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
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        stp     x9, x10, [sp, #32]
        ldp     x5, x6, [sp, #192]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [sp, #32]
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
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x3, x4, [sp, #144]
        ldr     x5, [x29, #48]
        ldr     x6, [x29, #56]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #160]
        ldp     x1, x11, [sp, #176]
        ldr     x12, [x29, #64]
        ldr     x13, [x29, #72]
        ldr     x14, [x29, #80]
        ldr     x2, [x29, #88]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #144]
        stp     x4, x5, [sp, #160]
        stp     x1, x2, [sp, #176]
        ldp     x3, x4, [sp, #48]
        ldr     x5, [sp, #192]
        ldr     x6, [sp, #200]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [sp, #64]
        ldp     x1, x11, [sp, #80]
        ldr     x12, [sp, #208]
        ldr     x13, [sp, #216]
        ldr     x14, [sp, #224]
        ldr     x2, [sp, #232]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [sp, #192]
        stp     x4, x5, [sp, #208]
        stp     x1, x2, [sp, #224]
        ldp     x5, x6, [sp, #192]
        ldp     x4, x3, [sp, #144]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #208]
        ldp     x4, x3, [sp, #160]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #224]
        ldp     x4, x3, [sp, #176]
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
        stp     x5, x6, [sp, #192]
        stp     x7, x8, [sp, #208]
        stp     x9, x10, [sp, #224]
        ldp     x24, x1, [x29, #96]
        ldp     x2, x3, [x29, #112]
        ldp     x4, x5, [x29, #128]
        orr     x6, x24, x1
        orr     x7, x2, x3
        orr     x8, x4, x5
        orr     x6, x6, x7
        orr     x6, x6, x8
        cmp     x6, xzr
        ldp     x24, x1, [sp]
        ldp     x19, x20, [x30]
        csel    x24, x24, x19, ne
        csel    x1, x1, x20, ne
        ldp     x2, x3, [sp, #16]
        ldp     x19, x20, [x30, #16]
        csel    x2, x2, x19, ne
        csel    x3, x3, x20, ne
        ldp     x4, x5, [sp, #32]
        ldp     x19, x20, [x30, #32]
        csel    x4, x4, x19, ne
        csel    x5, x5, x20, ne
        ldp     x6, x7, [sp, #192]
        ldp     x19, x20, [x30, #48]
        csel    x6, x6, x19, ne
        csel    x7, x7, x20, ne
        ldp     x8, x9, [sp, #208]
        ldp     x19, x20, [x30, #64]
        csel    x8, x8, x19, ne
        csel    x9, x9, x20, ne
        ldp     x10, x11, [sp, #224]
        ldp     x19, x20, [x30, #80]
        csel    x10, x10, x19, ne
        csel    x11, x11, x20, ne
        ldp     x12, x13, [sp, #240]
        mov     x19, #0xffffffff00000001
        mov     x20, #0x00000000ffffffff
        csel    x12, x12, x19, ne
        csel    x13, x13, x20, ne
        ldp     x14, x15, [sp, #256]
        mov     x19, #1
        csel    x14, x14, x19, ne
        csel    x15, x15, xzr, ne
        ldp     x16, x17, [sp, #272]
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
        CFI_STACKLOAD2(x19,x20,288)
        CFI_STACKLOAD2(x21,x22,304)
        CFI_STACKLOAD2(x23,x24,320)
        CFI_STACKLOAD2(x25,x26,336)
        CFI_STACKLOAD2(x27,x28,352)
        CFI_STACKLOAD2(x29,x30,368)
        CFI_INC_SP(384)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montinv_p384)

Lp384_montjscalarmul_alt_bignum_montinv_p384:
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
        mov     x12, #0xfffff00000000000
        orr     x10, x12, #0x0000000000000800
        stp     xzr, x10, [sp, #192]
        mov     x11, #0x00000000000007ff
        orr     x11, x11, #0x0000100000000000
        stp     x11, x12, [sp, #208]
        mov     x12, #0x0000000000000800
        stp     x11, x12, [sp, #224]
        mov     x21, #15
        mov     x22, #1
        b       Lp384_montjscalarmul_alt_inv_midloop
Lp384_montjscalarmul_alt_inv_loop:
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
Lp384_montjscalarmul_alt_inv_midloop:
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
        bne     Lp384_montjscalarmul_alt_inv_loop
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montinv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montmul_p384)

Lp384_montjscalarmul_alt_bignum_montmul_p384:
        CFI_START
        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        ldp     x3, x4, [x1]
        ldr     x5, [x2]
        ldr     x6, [x2, #8]
        mov     x7, #0xffffffff
        mov     x8, #1
        ldp     x9, x10, [x1, #16]
        ldp     x1, x11, [x1, #32]
        ldr     x12, [x2, #16]
        ldr     x13, [x2, #24]
        ldr     x14, [x2, #32]
        ldr     x2, [x2, #40]
        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x17, x4, x5
        umulh   x19, x4, x5
        mul     x20, x9, x5
        lsl     x21, x15, #32
        mul     x22, x3, x6
        umulh   x23, x9, x5
        mul     x24, x4, x6
        adds    x16, x17, x16
        adcs    x17, x20, x19
        mul     x19, x10, x5
        adcs    x19, x19, x23
        mul     x20, x1, x5
        umulh   x23, x10, x5
        adcs    x20, x20, x23
        mul     x23, x11, x5
        umulh   x25, x1, x5
        adcs    x23, x23, x25
        umulh   x5, x11, x5
        adc     x5, x5, xzr
        adds    x15, x15, x21
        lsr     x25, x15, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x6
        sub     x28, x16, x21
        subs    x21, x21, x26
        sbc     x25, x25, xzr
        add     x26, x28, x26
        adds    x25, x25, x15
        adc     x28, xzr, xzr
        cmp     x16, x21
        sbcs    x16, x17, x25
        sbcs    x17, x19, x28
        cset    x19, lo
        adds    x21, x26, x22
        adcs    x16, x16, x24
        mul     x22, x9, x6
        adcs    x17, x17, x22
        mul     x22, x10, x6
        adcs    x20, x20, x22
        mul     x22, x1, x6
        adcs    x22, x23, x22
        mul     x23, x11, x6
        adcs    x5, x5, x23
        adc     x23, xzr, xzr
        umulh   x24, x4, x6
        mul     x25, x3, x12
        adds    x16, x16, x27
        adcs    x17, x17, x24
        umulh   x24, x9, x6
        adcs    x20, x20, x24
        umulh   x24, x10, x6
        adcs    x22, x22, x24
        umulh   x24, x1, x6
        adcs    x5, x5, x24
        umulh   x6, x11, x6
        adc     x6, x23, x6
        mul     x23, x4, x12
        lsl     x24, x21, #32
        adds    x21, x21, x24
        lsr     x26, x21, #32
        cinc    x27, x26, cs
        sub     x28, x16, x24
        subs    x24, x24, x27
        sbc     x26, x26, xzr
        add     x27, x28, x27
        adds    x26, x26, x21
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x26
        sbcs    x17, x20, x19
        cset    x19, lo
        adds    x20, x27, x25
        adcs    x16, x16, x23
        mul     x23, x9, x12
        adcs    x17, x17, x23
        mul     x23, x10, x12
        adcs    x22, x22, x23
        mul     x23, x1, x12
        adcs    x5, x5, x23
        mul     x23, x11, x12
        adcs    x6, x6, x23
        adc     x23, xzr, xzr
        lsl     x24, x20, #32
        adds    x20, x20, x24
        lsr     x25, x20, #32
        cinc    x26, x25, cs
        umulh   x27, x3, x12
        adds    x16, x16, x27
        umulh   x27, x4, x12
        adcs    x17, x17, x27
        umulh   x27, x9, x12
        adcs    x22, x22, x27
        umulh   x27, x10, x12
        adcs    x5, x5, x27
        umulh   x27, x1, x12
        adcs    x6, x6, x27
        umulh   x12, x11, x12
        adc     x12, x23, x12
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x20
        adc     x19, x19, xzr
        cmp     x16, x24
        sbcs    x16, x17, x25
        sbcs    x17, x22, x19
        cset    x19, lo
        mul     x22, x3, x13
        adds    x22, x23, x22
        mul     x23, x4, x13
        adcs    x16, x16, x23
        mul     x23, x9, x13
        adcs    x17, x17, x23
        mul     x23, x10, x13
        adcs    x5, x5, x23
        mul     x23, x1, x13
        adcs    x6, x6, x23
        mul     x23, x11, x13
        adcs    x12, x12, x23
        adc     x23, xzr, xzr
        mul     x24, x3, x14
        umulh   x25, x3, x13
        adds    x16, x16, x25
        umulh   x25, x4, x13
        adcs    x17, x17, x25
        umulh   x25, x9, x13
        adcs    x5, x5, x25
        umulh   x25, x10, x13
        adcs    x6, x6, x25
        umulh   x25, x1, x13
        adcs    x12, x12, x25
        umulh   x13, x11, x13
        adc     x13, x23, x13
        lsl     x23, x22, #32
        adds    x22, x22, x23
        lsr     x25, x22, #32
        cinc    x26, x25, cs
        sub     x27, x16, x23
        subs    x23, x23, x26
        sbc     x25, x25, xzr
        add     x26, x27, x26
        adds    x25, x25, x22
        adc     x19, x19, xzr
        cmp     x16, x23
        sbcs    x16, x17, x25
        sbcs    x5, x5, x19
        cset    x17, lo
        adds    x19, x26, x24
        mul     x23, x4, x14
        adcs    x16, x16, x23
        mul     x23, x9, x14
        adcs    x5, x5, x23
        mul     x23, x10, x14
        adcs    x6, x6, x23
        mul     x23, x1, x14
        adcs    x12, x12, x23
        mul     x23, x11, x14
        adcs    x13, x13, x23
        adc     x23, xzr, xzr
        lsl     x24, x19, #32
        adds    x19, x19, x24
        lsr     x25, x19, #32
        cinc    x26, x25, cs
        mul     x27, x3, x2
        umulh   x28, x3, x14
        umulh   x3, x3, x2
        adds    x16, x16, x28
        umulh   x28, x4, x14
        adcs    x5, x5, x28
        umulh   x28, x9, x14
        adcs    x6, x6, x28
        umulh   x28, x10, x14
        adcs    x12, x12, x28
        umulh   x28, x1, x14
        adcs    x13, x13, x28
        umulh   x14, x11, x14
        adc     x14, x23, x14
        sub     x23, x16, x24
        subs    x24, x24, x26
        sbc     x25, x25, xzr
        add     x23, x23, x26
        adds    x25, x25, x19
        adc     x17, x17, xzr
        cmp     x16, x24
        sbcs    x5, x5, x25
        sbcs    x6, x6, x17
        cset    x16, lo
        adds    x17, x23, x27
        mul     x23, x4, x2
        adcs    x5, x5, x23
        mul     x23, x9, x2
        adcs    x6, x6, x23
        mul     x23, x10, x2
        adcs    x12, x12, x23
        mul     x23, x1, x2
        adcs    x13, x13, x23
        mul     x23, x11, x2
        adcs    x14, x14, x23
        adc     x23, xzr, xzr
        lsl     x24, x17, #32
        adds    x17, x17, x24
        lsr     x25, x17, #32
        cinc    x26, x25, cs
        umulh   x4, x4, x2
        adds    x3, x5, x3
        adcs    x4, x6, x4
        umulh   x5, x9, x2
        adcs    x5, x12, x5
        umulh   x6, x10, x2
        adcs    x6, x13, x6
        umulh   x1, x1, x2
        adcs    x1, x14, x1
        umulh   x2, x11, x2
        adc     x2, x23, x2
        sub     x9, x3, x24
        subs    x10, x24, x26
        sbc     x11, x25, xzr
        add     x9, x9, x26
        adds    x11, x11, x17
        adc     x12, x16, xzr
        cmp     x3, x10
        sbcs    x3, x4, x11
        sbcs    x4, x5, x12
        sbcs    x5, x6, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbc     x6, xzr, xzr
        adds    x9, x9, x15
        adcs    x3, x3, x21
        adcs    x4, x4, x20
        adcs    x5, x5, x22
        adcs    x1, x1, x19
        adcs    x2, x2, x17
        adc     x6, x6, xzr
        subs    x10, x9, x7
        adcs    x7, x3, x7
        adcs    x8, x4, x8
        adcs    x11, x5, xzr
        adcs    x12, x1, xzr
        adcs    x13, x2, xzr
        sbcs    xzr, x6, xzr
        csel    x6, x9, x10, lo
        csel    x3, x3, x7, lo
        csel    x4, x4, x8, lo
        csel    x5, x5, x11, lo
        csel    x1, x1, x12, lo
        csel    x2, x2, x13, lo
        stp     x6, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x1, x2, [x0, #32]
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montmul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
