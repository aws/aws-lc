// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for the P-384 generator
// Input scalar[6]; output res[18]
//
// extern void p384_jscalarmulbase
//   (uint64_t res[static 18],const uint64_t scalar[static 6]);
//
// Given a scalar n, returns a representation of n * G where G is the
// standard generator of the NIST elliptic curve P-384. The output is in
// Jacobian form with plain (not Montgomery) coordinates, like
// p384_jscalarmul: the triple (x,y,z) represents the affine point
// (x/z^2,y/z^3) when z is nonzero or the point at infinity (group
// identity) if z = 0. The coordinates are reduced mod p_384; the
// Montgomery-domain analog is p384_montjscalarmulbase. Any 384-bit
// scalar can be used (it is reduced mod n_384 first). If the result is the
// point at infinity (the scalar is a multiple of n_384) then the output has
// z coordinate zero.
//
// The method is the signed multi-comb of M. Hamburg, "Fast and compact
// elliptic-curve cryptography", IACR ePrint 2012/309, section 3.3, with
// the scalar folding and odd-forcing used for P-384 in BoringSSL (see the
// comment before ecp_nistz384_point_mul_base in p384-nistz.cc.inc), which
// let it use an incomplete mixed addition:
//
//  - The scalar is reduced to k = n mod n_384, which is then folded: if
//    k > (n_384 - 1) / 2 it is replaced by n_384 - k and the result is
//    negated at the end. If k is even it is then replaced by k + 1 and G
//    is subtracted at the end. Now k is odd and k <= (n_384 - 1) / 2.
//
//  - With u = (k - 1) / 2 + 2^384, k = sum_j (2 * u_j - 1) * 2^j over the
//    385 bits u_j (j = 0..384) of u, a representation with all digits +1
//    or -1. Bit j = 49 * m + 7 * t + i (0 <= i < 7) is tooth t of block m
//    at position i, for blocks m = 0..6 with teeth t = 0..6 and the top
//    block m = 7 with teeth t = 0..5.
//
//  - At position i, block m with teeth bits b_0, ..., b_(T-1) contributes
//    2^i * 2^(49*m) * sum_t (2 * b_t - 1) * 2^(7*t) * G. Flipping all the
//    bits negates this, so the table row for block m holds only the
//    points with b_(T-1) = 1 (64 affine points for m < 7 and 32 for the top
//    row, 480 in all), the others being the negations of these.
//
//  - For i = 6, 5, ..., 0, the accumulator is doubled (except for i = 6)
//    and the points for blocks m = 7, 6, ..., 0 at position i are added.
//    The first one just initializes the accumulator, so there are 6
//    doublings and 55 mixed additions, then one more to subtract G.
//
// No mixed addition is ever a doubling. At each addition A + B in the
// comb, the multipliers A and B of G are sums of +/- powers of 2 with
// disjoint exponents, so A != B, and |A - B| < n_384: the top digits of the
// folded scalar (+2^384 - 2^383 - 2^382, as k < 2^383) all lie on the top
// tooth of the top block and sum to only 2^382, so the terms of A and B
// cannot add up to more (see BoringSSL's comment for the details). In the
// final subtraction of G, the accumulator is k * G with k odd and
// 1 <= k <= (n_384 - 1) / 2, so it is not -G (mod n_384) either; it is G
// when k = 1, and then the sum is the point at infinity, which the mixed
// addition handles.
//
// Each lookup scans its whole table row with constant-time NEON
// selection, so the timing and memory access pattern do not depend on the
// scalar. The first two lookups use a scan loop; every later one is
// unrolled inside the previous mixed addition, a local copy of
// p384_jmixadd with the scan instructions inserted, which returns the
// selected entry in v20-v25. The scan instructions are spread one by one
// over the instructions of the mixed addition, mostly where its field
// operations do not use NEON. The doubling is a local copy of
// p384_jdouble.
//
// Standard ARM ABI: X0 = res, X1 = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmulbase)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmulbase)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmulbase)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48

// Stable homes for the result pointer and other values during the whole
// computation (the local point operations preserve x19-x29): the table
// base, the outer (position) and inner (row) loop counters, the pointer
// into the digits array, the two flags of the scalar transformation, the
// negation mask of the entry being selected and the table row being
// scanned (x29, the only register the scan may use, as the local point
// operations use all of x0-x28 except x18).

#define tab x19
#define outercount x20
#define res x21
#define digitptr x22
#define innercount x23
#define waseven x24
#define wasfolded x25
#define negmask x28
#define rowptr x29

// Intermediate variables on the stack: the accumulator (Jacobian), the
// table entry to add (affine), the accumulator with -G added, and the
// array of (bf,mask) pairs for the lookups in the order of use.

#define acc sp, #0
#define tabent sp, #(3*NUMSIZE)
#define fixup sp, #(5*NUMSIZE)
#define digits sp, #(8*NUMSIZE)

#define NSPACE 27*NUMSIZE

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                            \
        movk    nn, n1, lsl #16 __LF                                   \
        movk    nn, n2, lsl #32 __LF                                   \
        movk    nn, n3, lsl #48

// The comb digit for the teeth at bits sh, sh + 7, ..., sh + 7 * (T - 1)
// of the 128-bit hi:lo, with T = 7 teeth (combdigit7) or 6 (combdigit6),
// stored at x0 as the pair (bf,mask), advancing x0. In the window
// w = (hi:lo) >> sh the teeth are bits 0, 7, ..., 7 * (T - 1). The lower
// ones are gathered into bits 0, 1, ..., 5 of v = w AND x13, where
// x13 = 2^0 + 2^7 + ... + 2^35, by the steps v := v OR (v >> 6),
// v := v OR (v >> 12) and v := v OR (v >> 24), which leave junk only
// above bit 5. Then mask = w_(7*(T-1)) - 1 is all ones iff the top tooth
// is 0 (a negative digit), the entry index is (v XOR mask) mod 2^(T-1)
// and bf = index + 1. Uses x10, x11 and x12, and x13 as above.

#define combdigit7(hi,lo,sh)                        \
        extr    x10, hi, lo, sh __LF                \
        and     x11, x10, x13 __LF                  \
        orr     x11, x11, x11, lsr #6 __LF          \
        orr     x11, x11, x11, lsr #12 __LF         \
        orr     x11, x11, x11, lsr #24 __LF         \
        ubfx    x12, x10, #42, #1 __LF              \
        sub     x12, x12, #1 __LF                   \
        eor     x11, x11, x12 __LF                  \
        and     x11, x11, #63 __LF                  \
        add     x11, x11, #1 __LF                   \
        stp     x11, x12, [x0], #16

#define combdigit6(hi,lo,sh)                        \
        extr    x10, hi, lo, sh __LF                \
        and     x11, x10, x13 __LF                  \
        orr     x11, x11, x11, lsr #6 __LF          \
        orr     x11, x11, x11, lsr #12 __LF         \
        orr     x11, x11, x11, lsr #24 __LF         \
        ubfx    x12, x10, #35, #1 __LF              \
        sub     x12, x12, #1 __LF                   \
        eor     x11, x11, x12 __LF                  \
        and     x11, x11, #31 __LF                  \
        add     x11, x11, #1 __LF                   \
        stp     x11, x12, [x0], #16

// Store the selected table entry in v20-v25 to the affine point P, with
// the y coordinate negated (p_384 - y) if flag is nonzero. No reduction
// is needed since y is never zero for a table entry. Uses x0, x1, x3-x13.

#define storeentry(P,flag)                          \
        stp     q20, q21, [P] __LF                  \
        stp     q22, q23, [P+32] __LF               \
        stp     q24, q25, [P+64] __LF               \
        ldp     x6, x7, [P+48] __LF                 \
        ldp     x8, x9, [P+64] __LF                 \
        ldp     x10, x11, [P+80] __LF               \
        mov     x0, #0x00000000ffffffff __LF        \
        subs    x0, x0, x6 __LF                     \
        mov     x1, #0xffffffff00000000 __LF        \
        sbcs    x1, x1, x7 __LF                     \
        mov     x3, #0xfffffffffffffffe __LF        \
        sbcs    x3, x3, x8 __LF                     \
        mov     x4, #0xffffffffffffffff __LF        \
        sbcs    x5, x4, x9 __LF                     \
        sbcs    x12, x4, x10 __LF                   \
        sbc     x13, x4, x11 __LF                   \
        cmp     flag, xzr __LF                      \
        csel    x6, x0, x6, ne __LF                 \
        csel    x7, x1, x7, ne __LF                 \
        csel    x8, x3, x8, ne __LF                 \
        csel    x9, x5, x9, ne __LF                 \
        csel    x10, x12, x10, ne __LF              \
        csel    x11, x13, x11, ne __LF              \
        stp     x6, x7, [P+48] __LF                 \
        stp     x8, x9, [P+64] __LF                 \
        stp     x10, x11, [P+80]

// Set up the scan state for selecting entry bf - 1 inside the next mixed
// addition from the next (bf,mask) pair: v30 = (bf,bf), v29 = v31 = (1,1)
// and the mask in negmask. The caller sets rowptr to the table row.

#define scansetup                                   \
        ldp     x1, negmask, [digitptr], #16 __LF   \
        dup     v30.2d, x1 __LF                     \
        mov     v29.16b, v31.16b

S2N_BN_SYMBOL(p384_jscalarmulbase):
        CFI_START

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_PUSH2(x27,x28)
        CFI_PUSH2(x29,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument

        mov     res, x0

// Load the input scalar and reduce it mod n_384, i.e. conditionally
// subtract n_384, which is enough since 2^384 < 2 * n_384, giving k in
// x3..x8. The top three words of n_384 are all ones, so subtracting them
// with borrow is the same as adding zero with carry.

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

// Fold the scalar: x9..x14 = n_384 - k, and wasfolded = 1 iff
// k > (n_384 - 1) / 2, as the borrow of (n_384 - 1) / 2 - k, under
// which (with the same flags) k := n_384 - k. Now k <= (n_384 - 1) / 2
// < 2^383. The top three words of (n_384 - 1) / 2 are 2^64 - 1, 2^64 - 1
// and 2^63 - 1.

        mov     x0, #0xffffffffffffffff
        subs    x9, x15, x3
        sbcs    x10, x16, x4
        sbcs    x11, x17, x5
        sbcs    x12, x0, x6
        sbcs    x13, x0, x7
        sbc     x14, x0, x8

        movbig(x15, #0x7676, #0x0cb5, #0x6662, #0x94b9)
        movbig(x16, #0xac0d, #0x06d9, #0x2458, #0x53bd)
        movbig(x17, #0xe3b1, #0xa6c0, #0xfa1b, #0x96ef)
        mov     x1, #0x7fffffffffffffff
        cmp     x15, x3
        sbcs    xzr, x16, x4
        sbcs    xzr, x17, x5
        sbcs    xzr, x0, x6
        sbcs    xzr, x0, x7
        sbcs    xzr, x1, x8
        cset    wasfolded, cc
        csel    x3, x9, x3, cc
        csel    x4, x10, x4, cc
        csel    x5, x11, x5, cc
        csel    x6, x12, x6, cc
        csel    x7, x13, x7, cc
        csel    x8, x14, x8, cc

// Force k odd: waseven = 1 - k mod 2, and the comb is for k' = k OR 1,
// still <= (n_384 - 1) / 2 since that is odd; G is subtracted at the end
// if waseven. Encode k' as sum_{j=0}^{384} (2 * u_j - 1) * 2^j with
// u = (k' - 1) / 2 + 2^384 = floor(k / 2) + 2^384, which is put in x3..x8
// (bits 0..383) and x9 = 1 (bit 384).

        and     waseven, x3, #1
        eor     waseven, waseven, #1
        extr    x3, x4, x3, #1
        extr    x4, x5, x4, #1
        extr    x5, x6, x5, #1
        extr    x6, x7, x6, #1
        extr    x7, x8, x7, #1
        lsr     x8, x8, #1
        mov     x9, #1

// Compute the 56 comb digits as (bf,mask) pairs in the digits array, in
// the order of use: for each position i = 6, 5, ..., 0, the top block
// m = 7 (6 teeth) and then the blocks m = 6, 5, ..., 0 (7 teeth). The
// teeth of block m at position i are bits b, b + 7, ... of u with
// b = 49 * m + i, read from words b div 64 and b div 64 + 1 of u
// shifted right by b mod 64. A dummy pair (1,0) follows, for the scan
// done in the last addition, whose result is not used.

        add     x0, digits
        movbig(x13, #0x0000, #0x0008, #0x1020, #0x4081)

// Position i = 6: the top block, then blocks 6, 5, ..., 0

        combdigit6(x9,x8,#29)
        combdigit7(x8,x7,#44)
        combdigit7(x7,x6,#59)
        combdigit7(x7,x6,#10)
        combdigit7(x6,x5,#25)
        combdigit7(x5,x4,#40)
        combdigit7(x4,x3,#55)
        combdigit7(x4,x3,#6)

// Position i = 5: the top block, then blocks 6, 5, ..., 0

        combdigit6(x9,x8,#28)
        combdigit7(x8,x7,#43)
        combdigit7(x7,x6,#58)
        combdigit7(x7,x6,#9)
        combdigit7(x6,x5,#24)
        combdigit7(x5,x4,#39)
        combdigit7(x4,x3,#54)
        combdigit7(x4,x3,#5)

// Position i = 4: the top block, then blocks 6, 5, ..., 0

        combdigit6(x9,x8,#27)
        combdigit7(x8,x7,#42)
        combdigit7(x7,x6,#57)
        combdigit7(x7,x6,#8)
        combdigit7(x6,x5,#23)
        combdigit7(x5,x4,#38)
        combdigit7(x4,x3,#53)
        combdigit7(x4,x3,#4)

// Position i = 3: the top block, then blocks 6, 5, ..., 0

        combdigit6(x9,x8,#26)
        combdigit7(x8,x7,#41)
        combdigit7(x7,x6,#56)
        combdigit7(x7,x6,#7)
        combdigit7(x6,x5,#22)
        combdigit7(x5,x4,#37)
        combdigit7(x4,x3,#52)
        combdigit7(x4,x3,#3)

// Position i = 2: the top block, then blocks 6, 5, ..., 0

        combdigit6(x9,x8,#25)
        combdigit7(x8,x7,#40)
        combdigit7(x7,x6,#55)
        combdigit7(x7,x6,#6)
        combdigit7(x6,x5,#21)
        combdigit7(x5,x4,#36)
        combdigit7(x4,x3,#51)
        combdigit7(x4,x3,#2)

// Position i = 1: the top block, then blocks 6, 5, ..., 0

        combdigit6(x9,x8,#24)
        combdigit7(x8,x7,#39)
        combdigit7(x7,x6,#54)
        combdigit7(x7,x6,#5)
        combdigit7(x6,x5,#20)
        combdigit7(x5,x4,#35)
        combdigit7(x4,x3,#50)
        combdigit7(x4,x3,#1)

// Position i = 0: the top block, then blocks 6, 5, ..., 0

        combdigit6(x9,x8,#23)
        combdigit7(x8,x7,#38)
        combdigit7(x7,x6,#53)
        combdigit7(x7,x6,#4)
        combdigit7(x6,x5,#19)
        combdigit7(x5,x4,#34)
        combdigit7(x4,x3,#49)
        combdigit7(x4,x3,#0)

        mov     x11, #1
        stp     x11, xzr, [x0]

// Point at the table and the digits, and set up the constant v31 = (1,1)
// for the scans

#if defined(__ELF__)
        adrp    tab, S2N_BN_SYMBOL(p384_jscalarmulbase_table)
        add     tab, tab, :lo12:S2N_BN_SYMBOL(p384_jscalarmulbase_table)
#else
        adrp    tab, S2N_BN_SYMBOL(p384_jscalarmulbase_table)@PAGE
        add     tab, tab, S2N_BN_SYMBOL(p384_jscalarmulbase_table)@PAGEOFF
#endif
        add     digitptr, digits
        mov     x0, #1
        dup     v31.2d, x0

// First lookup, from the top row for i = 6, by a scan loop as in other
// s2n-bignum code: entry e (e = 0..31) is taken iff bf > e, so the last
// one taken is entry bf - 1. The lanes of v29 hold e, those of v30 hold
// bf and those of v31 hold 1. The entry, with y negated if the mask is
// nonzero, is the initial accumulator, with z = 1.

        ldp     x1, x2, [digitptr], #16
        mov     x0, tab
        dup     v30.2d, x1
        movi    v29.16b, #0
        movi    v20.16b, #0
        movi    v21.16b, #0
        movi    v22.16b, #0
        movi    v23.16b, #0
        movi    v24.16b, #0
        movi    v25.16b, #0
        mov     x3, #32

Lp384_jscalarmulbase_scantop:
        cmhi    v28.2d, v30.2d, v29.2d
        add     v29.2d, v29.2d, v31.2d
        ldp     q0, q1, [x0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        add     x0, x0, #96
        bit     v20.16b, v0.16b, v28.16b
        bit     v21.16b, v1.16b, v28.16b
        bit     v22.16b, v2.16b, v28.16b
        bit     v23.16b, v3.16b, v28.16b
        bit     v24.16b, v4.16b, v28.16b
        bit     v25.16b, v5.16b, v28.16b
        subs    x3, x3, #1
        bne     Lp384_jscalarmulbase_scantop

        storeentry(acc,x2)
        mov     x0, #1
        stp     x0, xzr, [acc+96]
        stp     xzr, xzr, [acc+112]
        stp     xzr, xzr, [acc+128]

// Second lookup, from row 6 for i = 6, by the same kind of scan loop, into
// tabent

        ldp     x1, x2, [digitptr], #16
        add     x0, tab, #3072
        dup     v30.2d, x1
        movi    v29.16b, #0
        movi    v20.16b, #0
        movi    v21.16b, #0
        movi    v22.16b, #0
        movi    v23.16b, #0
        movi    v24.16b, #0
        movi    v25.16b, #0
        mov     x3, #64

Lp384_jscalarmulbase_scanrow6:
        cmhi    v28.2d, v30.2d, v29.2d
        add     v29.2d, v29.2d, v31.2d
        ldp     q0, q1, [x0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        add     x0, x0, #96
        bit     v20.16b, v0.16b, v28.16b
        bit     v21.16b, v1.16b, v28.16b
        bit     v22.16b, v2.16b, v28.16b
        bit     v23.16b, v3.16b, v28.16b
        bit     v24.16b, v4.16b, v28.16b
        bit     v25.16b, v5.16b, v28.16b
        subs    x3, x3, #1
        bne     Lp384_jscalarmulbase_scanrow6

        storeentry(tabent,x2)

// Main loop for i = 6, 5, ..., 0, with outercount = i + 1. Each iteration
// doubles the accumulator and adds the top row entry and then the entries
// for rows 6, 5, ..., 0, but the first starts with the rows, as the top
// row entry already gave the accumulator. From now on each lookup is
// scanned inside the previous mixed addition: on the call v30 = (bf,bf),
// v29 = v31 = (1,1) and rowptr = the table row, and the entry comes back
// in v20-v25 while negmask holds its mask. At the loop head, v20-v25 and
// negmask hold the top row entry for i.

        add     rowptr, tab, #3072
        mov     outercount, #7
        b       Lp384_jscalarmulbase_innerstart

Lp384_jscalarmulbase_outerloop:

// Double, then add the top row entry for i while selecting the entry
// for row 6. The specification of the doubling allows it to change v31
// (this copy does not), so v31 = (1,1) is set again.

        storeentry(tabent,negmask)
        add     x0, acc
        add     x1, acc
        CFI_BL(Lp384_jscalarmulbase_p384_jdouble)

        mov     x0, #1
        dup     v31.2d, x0
        add     rowptr, tab, #3072
        scansetup
        add     x0, acc
        add     x1, acc
        add     x2, tabent
        CFI_BL(Lp384_jscalarmulbase_p384_jmixadd_scan)
        storeentry(tabent,negmask)

// Add the entries for rows 6, 5, ..., 1, while selecting those for rows
// 5, 4, ..., 0 (each row follows the previous one in the table)

Lp384_jscalarmulbase_innerstart:
        mov     innercount, #6

Lp384_jscalarmulbase_innerloop:
        add     rowptr, rowptr, #4096
        add     rowptr, rowptr, #2048
        scansetup
        add     x0, acc
        add     x1, acc
        add     x2, tabent
        CFI_BL(Lp384_jscalarmulbase_p384_jmixadd_scan)
        storeentry(tabent,negmask)
        subs    innercount, innercount, #1
        bne     Lp384_jscalarmulbase_innerloop

// Add the entry for row 0, while selecting the top row entry for the
// next i. The scan reads 64 entries, so also the first 32 of row 6, but
// those are never taken since bf <= 32. After the last row 0 entry it
// uses the dummy pair (1,0) and its result is not used.

        mov     rowptr, tab
        scansetup
        add     x0, acc
        add     x1, acc
        add     x2, tabent
        CFI_BL(Lp384_jscalarmulbase_p384_jmixadd_scan)

        subs    outercount, outercount, #1
        bne     Lp384_jscalarmulbase_outerloop

// Subtract G: fixup = acc + (-G), with a dummy scan (bf = 1) whose
// result is not used. The accumulator is k' * G with k' odd and
// 1 <= k' <= (n_384 - 1) / 2, so this is not a doubling. If k' = 1 the
// sum is the point at infinity (z = 0); it is the result only when the
// scalar was 0 mod n_384 (then k = 0, so waseven). -G is just after the
// table.

        mov     v30.16b, v31.16b
        mov     v29.16b, v31.16b
        add     x0, fixup
        add     x1, acc
        add     x2, tab, #45056
        add     x2, x2, #1024
        CFI_BL(Lp384_jscalarmulbase_p384_jmixadd_scan)

// The result is fixup if waseven, else acc; write its x and z
// coordinates to the output

        cmp     waseven, xzr
        ldp     x0, x1, [acc]
        ldp     x2, x3, [fixup]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res]
        ldp     x0, x1, [acc+16]
        ldp     x2, x3, [fixup+16]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res, #16]
        ldp     x0, x1, [acc+32]
        ldp     x2, x3, [fixup+32]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res, #32]
        ldp     x0, x1, [acc+96]
        ldp     x2, x3, [fixup+96]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res, #96]
        ldp     x0, x1, [acc+112]
        ldp     x2, x3, [fixup+112]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res, #112]
        ldp     x0, x1, [acc+128]
        ldp     x2, x3, [fixup+128]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res, #128]

// Its y coordinate, negated (p_384 - y) if wasfolded, in which case the
// result is not the point at infinity, so y is nonzero

        ldp     x4, x5, [acc+48]
        ldp     x6, x7, [acc+64]
        ldp     x8, x9, [acc+80]
        ldp     x10, x11, [fixup+48]
        ldp     x12, x13, [fixup+64]
        ldp     x14, x15, [fixup+80]
        csel    x4, x10, x4, ne
        csel    x5, x11, x5, ne
        csel    x6, x12, x6, ne
        csel    x7, x13, x7, ne
        csel    x8, x14, x8, ne
        csel    x9, x15, x9, ne

        mov     x10, #0x00000000ffffffff
        subs    x10, x10, x4
        mov     x11, #0xffffffff00000000
        sbcs    x11, x11, x5
        mov     x12, #0xfffffffffffffffe
        sbcs    x12, x12, x6
        mov     x13, #0xffffffffffffffff
        sbcs    x14, x13, x7
        sbcs    x15, x13, x8
        sbc     x16, x13, x9
        cmp     wasfolded, xzr
        csel    x4, x10, x4, ne
        csel    x5, x11, x5, ne
        csel    x6, x12, x6, ne
        csel    x7, x14, x7, ne
        csel    x8, x15, x8, ne
        csel    x9, x16, x9, ne
        stp     x4, x5, [res, #48]
        stp     x6, x7, [res, #64]
        stp     x8, x9, [res, #80]

// Restore stack and registers and return

        CFI_INC_SP(NSPACE)
        CFI_POP2(x29,x30)
        CFI_POP2(x27,x28)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmulbase)

// Local copy of p384_jmixadd with the selection of entry bf - 1 of the
// 64-entry table row at x29 into v20-v25 (if v30 = (bf,bf) with
// 1 <= bf <= 64 and v29 = v31 = (1,1)) interleaved with it. Entry 0 is
// loaded into v20-v25, and then for each entry E = 1, ..., 63
// (v29 = (E,E)), v28 := (v30 > v29) by cmhi and v29 is incremented, then
// each of its 6 chunks in turn is loaded into v26 or v27 (alternately)
// and bit puts it into v20-v25 where v28 is all ones, so entry E replaces
// v20-v25 iff bf > E and the last entry taken is bf - 1. The scan
// instructions write only v20-v29, read only x29, v20-v31 and the table
// row, and change no flags, and the mixed addition uses none of these
// registers (its field operations use v0-v7, v16-v19 and x0-x28 except
// x18). The 888 scan instructions are spread evenly over the positions of
// the mixed addition outside the stretches of its field operations from
// their first to their last NEON instruction. The other instructions are
// exactly those of p384_jmixadd, in the same order.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_p384_jmixadd_scan)

Lp384_jscalarmulbase_p384_jmixadd_scan:
        CFI_START
        CFI_DEC_SP(432)
        CFI_STACKSAVE2X(x19,x20,352,360)
        CFI_STACKSAVE2X(x21,x22,368,376)
        CFI_STACKSAVE2X(x23,x24,384,392)
        CFI_STACKSAVE2X(x25,x26,400,408)
        CFI_STACKSAVE2X(x27,x28,416,424)
        mov     x27, x1
        mov     x28, x2
        ldr     q20, [x29]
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
        ldr     q21, [x29, #16]
        adds    x19, x19, x22
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        ldr     q22, [x29, #32]
        adcs    x7, x7, x25
        adc     x20, x20, x26
        ldr     q23, [x29, #48]
        adds    x22, x6, x21
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        ldr     q24, [x29, #64]
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        ldr     q25, [x29, #80]
        adc     x20, x20, xzr
        adds    x13, x13, x21
        adcs    x15, x15, x19
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        add     v29.2d, v29.2d, v31.2d
        adcs    x4, x4, x23
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        ldr     q26, [x29, #96]
        adcs    x7, xzr, x7
        adc     x16, xzr, x20
        bit     v20.16b, v26.16b, v28.16b
        mul     x17, x9, x10
        umulh   x19, x9, x10
        mul     x20, x9, x11
        ldr     q27, [x29, #112]
        umulh   x21, x9, x11
        mul     x22, x10, x11
        bit     v21.16b, v27.16b, v28.16b
        umulh   x23, x10, x11
        adds    x19, x19, x20
        adcs    x20, x21, x22
        ldr     q26, [x29, #128]
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        bit     v22.16b, v26.16b, v28.16b
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        ldr     q27, [x29, #144]
        adc     x22, xzr, xzr
        mul     x23, x9, x9
        umulh   x9, x9, x9
        bit     v23.16b, v27.16b, v28.16b
        mul     x24, x10, x10
        umulh   x10, x10, x10
        ldr     q26, [x29, #160]
        mul     x25, x11, x11
        umulh   x11, x11, x11
        adds    x9, x17, x9
        bit     v24.16b, v26.16b, v28.16b
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        ldr     q27, [x29, #176]
        adcs    x19, x21, x25
        adc     x11, x22, x11
        subs    x13, x13, x23
        bit     v25.16b, v27.16b, v28.16b
        sbcs    x9, x15, x9
        sbcs    x8, x8, x17
        cmhi    v28.2d, v30.2d, v29.2d
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        add     v29.2d, v29.2d, v31.2d
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        ldr     q26, [x29, #192]
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        bit     v20.16b, v26.16b, v28.16b
        orr     x15, x15, x4, lsl #32
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        ldr     q27, [x29, #208]
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        bit     v21.16b, v27.16b, v28.16b
        lsr     x19, x6, #32
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        ldr     q26, [x29, #224]
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        bit     v22.16b, v26.16b, v28.16b
        adds    x14, x14, x3
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        ldr     q27, [x29, #240]
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        bit     v23.16b, v27.16b, v28.16b
        adcs    x8, x8, x10
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        ldr     q26, [x29, #256]
        adcs    x4, x16, x4
        adcs    x5, x17, x5
        bit     v24.16b, v26.16b, v28.16b
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        ldr     q27, [x29, #272]
        adc     x23, xzr, xzr
        adds    x12, x12, x11
        bit     v25.16b, v27.16b, v28.16b
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x5, x8, x6
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        add     v29.2d, v29.2d, v31.2d
        adc     x8, x23, xzr
        subs    x9, x14, x11
        ldr     q26, [x29, #288]
        sbcs    x10, x12, x15
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        bit     v20.16b, v26.16b, v28.16b
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        ldr     q27, [x29, #304]
        sbcs    x6, x6, x21
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        bit     v21.16b, v27.16b, v28.16b
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        ldr     q26, [x29, #320]
        orr     x12, x12, x7, lsl #32
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        bit     v22.16b, v26.16b, v28.16b
        adds    x14, x7, x11
        adcs    x15, x6, x12
        ldr     q27, [x29, #336]
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        sub     x8, x13, x8
        bit     v23.16b, v27.16b, v28.16b
        subs    x6, x6, x11
        sbcs    x11, x14, x12
        ldr     q26, [x29, #352]
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        bit     v24.16b, v26.16b, v28.16b
        mov     x13, #0xffffffff
        mov     x14, #1
        subs    x15, x6, x13
        ldr     q27, [x29, #368]
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        bit     v25.16b, v27.16b, v28.16b
        adcs    x16, x7, xzr
        adc     x17, x12, xzr
        adds    x6, x9, x6
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        add     v29.2d, v29.2d, v31.2d
        adcs    x7, x3, x7
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        ldr     q26, [x29, #384]
        adds    x9, x9, x15
        adcs    x10, x10, x13
        bit     v20.16b, v26.16b, v28.16b
        adcs    x1, x1, x14
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        ldr     q27, [x29, #400]
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        bit     v21.16b, v27.16b, v28.16b
        csel    x9, x10, x11, cs
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        ldr     q26, [x29, #416]
        csel    x4, x4, x12, cs
        csel    x5, x5, x19, cs
        bit     v22.16b, v26.16b, v28.16b
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        stp     x4, x5, [sp, #96]
        ldr     q27, [x29, #432]
        ldp     x3, x4, [x27, #96]
        ldp     x5, x6, [x27, #112]
        ldp     x7, x8, [x27, #128]
        bit     v23.16b, v27.16b, v28.16b
        ldp     x9, x10, [x28, #48]
        ldp     x11, x12, [x28, #64]
        ldr     q26, [x29, #448]
        ldp     x13, x14, [x28, #80]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        bit     v24.16b, v26.16b, v28.16b
        sbcs    x5, x8, x5
        csetm   x6, cc
        ldr     q27, [x29, #464]
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        bit     v25.16b, v27.16b, v28.16b
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        cmhi    v28.2d, v30.2d, v29.2d
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        add     v29.2d, v29.2d, v31.2d
        sbcs    x9, x11, x14
        csetm   x10, cc
        ldr     q26, [x29, #480]
        eor     x7, x7, x10
        eor     x8, x8, x10
        eor     x9, x9, x10
        bit     v20.16b, v26.16b, v28.16b
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        ldr     q27, [x29, #496]
        sbc     x9, x9, x10
        eor     x6, x6, x10
        mul     x10, x3, x7
        bit     v21.16b, v27.16b, v28.16b
        mul     x11, x4, x8
        mul     x12, x5, x9
        ldr     q26, [x29, #512]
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
        bit     v22.16b, v26.16b, v28.16b
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        ldr     q27, [x29, #528]
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        bit     v23.16b, v27.16b, v28.16b
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        ldr     q26, [x29, #544]
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        bit     v24.16b, v26.16b, v28.16b
        ldp     x17, x19, [x27, #120]
        ldp     x20, x21, [x28, #72]
        subs    x17, x17, x19
        ldr     q27, [x29, #560]
        cneg    x17, x17, cc
        csetm   x19, cc
        bit     v25.16b, v27.16b, v28.16b
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        cmhi    v28.2d, v30.2d, v29.2d
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        add     v29.2d, v29.2d, v31.2d
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        ldr     q26, [x29, #576]
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        bit     v20.16b, v26.16b, v28.16b
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     q27, [x29, #592]
        ldr     x17, [x27, #120]
        ldr     x19, [x27, #136]
        ldr     x20, [x28, #72]
        bit     v21.16b, v27.16b, v28.16b
        ldr     x21, [x28, #88]
        subs    x17, x17, x19
        ldr     q26, [x29, #608]
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        bit     v22.16b, v26.16b, v28.16b
        cneg    x20, x20, cc
        mul     x21, x17, x20
        ldr     q27, [x29, #624]
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        bit     v23.16b, v27.16b, v28.16b
        eor     x20, x21, x19
        cmn     x19, #1
        ldr     q26, [x29, #640]
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        bit     v24.16b, v26.16b, v28.16b
        adc     x14, x14, x19
        ldp     x1, x17, [x27, #128]
        ldr     q27, [x29, #656]
        ldp     x2, x19, [x28, #80]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        bit     v25.16b, v27.16b, v28.16b
        csetm   x17, cc
        subs    x2, x19, x2
        cmhi    v28.2d, v30.2d, v29.2d
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        add     v29.2d, v29.2d, v31.2d
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        ldr     q26, [x29, #672]
        cmn     x2, #1
        adcs    x11, x11, x17
        bit     v20.16b, v26.16b, v28.16b
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        ldr     q27, [x29, #688]
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        bit     v21.16b, v27.16b, v28.16b
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        ldr     q26, [x29, #704]
        adds    x7, x7, x9
        adcs    x9, x10, x15
        bit     v22.16b, v26.16b, v28.16b
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        ldr     q27, [x29, #720]
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        bit     v23.16b, v27.16b, v28.16b
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     q26, [x29, #736]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        bit     v24.16b, v26.16b, v28.16b
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        ldr     q27, [x29, #752]
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        bit     v25.16b, v27.16b, v28.16b
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        cmhi    v28.2d, v30.2d, v29.2d
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        add     v29.2d, v29.2d, v31.2d
        adds    x6, x6, x3
        adcs    x11, x11, x4
        ldr     q26, [x29, #768]
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        bit     v20.16b, v26.16b, v28.16b
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        ldr     q27, [x29, #784]
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        bit     v21.16b, v27.16b, v28.16b
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        ldr     q26, [x29, #800]
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        bit     v22.16b, v26.16b, v28.16b
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        ldr     q27, [x29, #816]
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        bit     v23.16b, v27.16b, v28.16b
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        ldr     q26, [x29, #832]
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        bit     v24.16b, v26.16b, v28.16b
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        ldr     q27, [x29, #848]
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        bit     v25.16b, v27.16b, v28.16b
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        cmhi    v28.2d, v30.2d, v29.2d
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        add     v29.2d, v29.2d, v31.2d
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        ldr     q26, [x29, #864]
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        bit     v20.16b, v26.16b, v28.16b
        sub     x8, x12, x8
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        ldr     q27, [x29, #880]
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        bit     v21.16b, v27.16b, v28.16b
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        ldr     q26, [x29, #896]
        subs    x14, x1, x12
        adcs    x12, x10, x12
        bit     v22.16b, v26.16b, v28.16b
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        ldr     q27, [x29, #912]
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        bit     v23.16b, v27.16b, v28.16b
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        ldr     q26, [x29, #928]
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        bit     v24.16b, v26.16b, v28.16b
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        ldr     q27, [x29, #944]
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        bit     v25.16b, v27.16b, v28.16b
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        cmhi    v28.2d, v30.2d, v29.2d
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        add     v29.2d, v29.2d, v31.2d
        stp     x1, x6, [sp, #112]
        stp     x3, x2, [sp, #128]
        ldr     q26, [x29, #960]
        stp     x4, x5, [sp, #144]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        bit     v20.16b, v26.16b, v28.16b
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [x28]
        ldr     q27, [x29, #976]
        ldp     x11, x12, [x28, #16]
        ldp     x13, x14, [x28, #32]
        subs    x3, x6, x3
        bit     v21.16b, v27.16b, v28.16b
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        ldr     q26, [x29, #992]
        eor     x3, x3, x6
        eor     x4, x4, x6
        bit     v22.16b, v26.16b, v28.16b
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        ldr     q27, [x29, #1008]
        sbc     x5, x5, x6
        subs    x7, x9, x12
        bit     v23.16b, v27.16b, v28.16b
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        ldr     q26, [x29, #1024]
        eor     x7, x7, x10
        eor     x8, x8, x10
        bit     v24.16b, v26.16b, v28.16b
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        ldr     q27, [x29, #1040]
        sbc     x9, x9, x10
        eor     x6, x6, x10
        bit     v25.16b, v27.16b, v28.16b
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        cmhi    v28.2d, v30.2d, v29.2d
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
        add     v29.2d, v29.2d, v31.2d
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        ldr     q26, [x29, #1056]
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        bit     v20.16b, v26.16b, v28.16b
        adc     x19, x14, xzr
        adds    x16, x16, x9
        ldr     q27, [x29, #1072]
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        bit     v21.16b, v27.16b, v28.16b
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [x28, #24]
        ldr     q26, [x29, #1088]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        bit     v22.16b, v26.16b, v28.16b
        subs    x20, x21, x20
        cneg    x20, x20, cc
        ldr     q27, [x29, #1104]
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        bit     v23.16b, v27.16b, v28.16b
        eor     x17, x17, x19
        eor     x20, x21, x19
        ldr     q26, [x29, #1120]
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        bit     v24.16b, v26.16b, v28.16b
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        ldr     q27, [x29, #1136]
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        ldr     x19, [sp, #104]
        bit     v25.16b, v27.16b, v28.16b
        ldr     x20, [x28, #24]
        ldr     x21, [x28, #40]
        subs    x17, x17, x19
        cmhi    v28.2d, v30.2d, v29.2d
        cneg    x17, x17, cc
        csetm   x19, cc
        add     v29.2d, v29.2d, v31.2d
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        ldr     q26, [x29, #1152]
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        bit     v20.16b, v26.16b, v28.16b
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        ldr     q27, [x29, #1168]
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        bit     v21.16b, v27.16b, v28.16b
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #96]
        ldr     q26, [x29, #1184]
        ldp     x2, x19, [x28, #32]
        subs    x1, x1, x17
        bit     v22.16b, v26.16b, v28.16b
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        ldr     q27, [x29, #1200]
        cneg    x2, x2, cc
        mul     x19, x1, x2
        bit     v23.16b, v27.16b, v28.16b
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        ldr     q26, [x29, #1216]
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        bit     v24.16b, v26.16b, v28.16b
        adcs    x1, x13, x1
        adc     x2, x14, x2
        ldr     q27, [x29, #1232]
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        bit     v25.16b, v27.16b, v28.16b
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        cmhi    v28.2d, v30.2d, v29.2d
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        add     v29.2d, v29.2d, v31.2d
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        ldr     q26, [x29, #1248]
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        bit     v20.16b, v26.16b, v28.16b
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldr     q27, [x29, #1264]
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        bit     v21.16b, v27.16b, v28.16b
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        ldr     q26, [x29, #1280]
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        bit     v22.16b, v26.16b, v28.16b
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        ldr     q27, [x29, #1296]
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        bit     v23.16b, v27.16b, v28.16b
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        ldr     q26, [x29, #1312]
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        bit     v24.16b, v26.16b, v28.16b
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        ldr     q27, [x29, #1328]
        adds    x3, x14, x3
        adcs    x4, x15, x4
        bit     v25.16b, v27.16b, v28.16b
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        add     v29.2d, v29.2d, v31.2d
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        ldr     q26, [x29, #1344]
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        bit     v20.16b, v26.16b, v28.16b
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        ldr     q27, [x29, #1360]
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        bit     v21.16b, v27.16b, v28.16b
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        ldr     q26, [x29, #1376]
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        bit     v22.16b, v26.16b, v28.16b
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        ldr     q27, [x29, #1392]
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        bit     v23.16b, v27.16b, v28.16b
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        ldr     q26, [x29, #1408]
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        bit     v24.16b, v26.16b, v28.16b
        sub     x8, x12, x8
        subs    x1, x1, x10
        ldr     q27, [x29, #1424]
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        bit     v25.16b, v27.16b, v28.16b
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        cmhi    v28.2d, v30.2d, v29.2d
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        add     v29.2d, v29.2d, v31.2d
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        ldr     q26, [x29, #1440]
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        bit     v20.16b, v26.16b, v28.16b
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        ldr     q27, [x29, #1456]
        adc     x17, x7, xzr
        adds    x6, x6, x14
        bit     v21.16b, v27.16b, v28.16b
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        ldr     q26, [x29, #1472]
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        bit     v22.16b, v26.16b, v28.16b
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        ldr     q27, [x29, #1488]
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        bit     v23.16b, v27.16b, v28.16b
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        ldr     q26, [x29, #1504]
        stp     x4, x5, [sp, #192]
        ldp     x3, x4, [sp, #64]
        bit     v24.16b, v26.16b, v28.16b
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        ldr     q27, [x29, #1520]
        ldp     x11, x12, [sp, #128]
        ldp     x13, x14, [sp, #144]
        bit     v25.16b, v27.16b, v28.16b
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        cmhi    v28.2d, v30.2d, v29.2d
        csetm   x6, cc
        eor     x3, x3, x6
        eor     x4, x4, x6
        add     v29.2d, v29.2d, v31.2d
        eor     x5, x5, x6
        subs    x3, x3, x6
        ldr     q26, [x29, #1536]
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        subs    x7, x9, x12
        bit     v20.16b, v26.16b, v28.16b
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        ldr     q27, [x29, #1552]
        csetm   x10, cc
        eor     x7, x7, x10
        eor     x8, x8, x10
        bit     v21.16b, v27.16b, v28.16b
        eor     x9, x9, x10
        subs    x7, x7, x10
        ldr     q26, [x29, #1568]
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        bit     v22.16b, v26.16b, v28.16b
        mul     x10, x3, x7
        mul     x11, x4, x8
        ldr     q27, [x29, #1584]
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
        bit     v23.16b, v27.16b, v28.16b
        adds    x11, x11, x13
        adcs    x13, x14, x15
        ldr     q26, [x29, #1600]
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        bit     v24.16b, v26.16b, v28.16b
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        adds    x16, x16, x9
        ldr     q27, [x29, #1616]
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        bit     v25.16b, v27.16b, v28.16b
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #88]
        ldp     x20, x21, [sp, #136]
        cmhi    v28.2d, v30.2d, v29.2d
        subs    x17, x17, x19
        cneg    x17, x17, cc
        add     v29.2d, v29.2d, v31.2d
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        ldr     q26, [x29, #1632]
        mul     x21, x17, x20
        umulh   x17, x17, x20
        bit     v20.16b, v26.16b, v28.16b
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        ldr     q27, [x29, #1648]
        cmn     x19, #1
        adcs    x15, x15, x20
        bit     v21.16b, v27.16b, v28.16b
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        ldr     q26, [x29, #1664]
        adc     x14, x14, x19
        ldr     x17, [sp, #88]
        bit     v22.16b, v26.16b, v28.16b
        ldr     x19, [sp, #104]
        ldr     x20, [sp, #136]
        ldr     x21, [sp, #152]
        ldr     q27, [x29, #1680]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        bit     v23.16b, v27.16b, v28.16b
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        ldr     q26, [x29, #1696]
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        bit     v24.16b, v26.16b, v28.16b
        eor     x17, x17, x19
        eor     x20, x21, x19
        ldr     q27, [x29, #1712]
        cmn     x19, #1
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        bit     v25.16b, v27.16b, v28.16b
        adcs    x13, x13, x19
        adc     x14, x14, x19
        cmhi    v28.2d, v30.2d, v29.2d
        ldp     x1, x17, [sp, #96]
        ldp     x2, x19, [sp, #144]
        subs    x1, x1, x17
        add     v29.2d, v29.2d, v31.2d
        cneg    x1, x1, cc
        csetm   x17, cc
        ldr     q26, [x29, #1728]
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        bit     v20.16b, v26.16b, v28.16b
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        ldr     q27, [x29, #1744]
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        bit     v21.16b, v27.16b, v28.16b
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        ldr     q26, [x29, #1760]
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        bit     v22.16b, v26.16b, v28.16b
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        ldr     q27, [x29, #1776]
        adc     x2, x2, xzr
        adds    x7, x7, x9
        bit     v23.16b, v27.16b, v28.16b
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        ldr     q26, [x29, #1792]
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        bit     v24.16b, v26.16b, v28.16b
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        ldr     q27, [x29, #1808]
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        bit     v25.16b, v27.16b, v28.16b
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        cmhi    v28.2d, v30.2d, v29.2d
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        add     v29.2d, v29.2d, v31.2d
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        ldr     q26, [x29, #1824]
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        bit     v20.16b, v26.16b, v28.16b
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        ldr     q27, [x29, #1840]
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        bit     v21.16b, v27.16b, v28.16b
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        ldr     q26, [x29, #1856]
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        bit     v22.16b, v26.16b, v28.16b
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        ldr     q27, [x29, #1872]
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        bit     v23.16b, v27.16b, v28.16b
        adds    x11, x11, x13
        adcs    x3, x12, x3
        ldr     q26, [x29, #1888]
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        bit     v24.16b, v26.16b, v28.16b
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        ldr     q27, [x29, #1904]
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        bit     v25.16b, v27.16b, v28.16b
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        cmhi    v28.2d, v30.2d, v29.2d
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        add     v29.2d, v29.2d, v31.2d
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        ldr     q26, [x29, #1920]
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        bit     v20.16b, v26.16b, v28.16b
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        ldr     q27, [x29, #1936]
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        bit     v21.16b, v27.16b, v28.16b
        adc     x15, x8, xzr
        sub     x8, x12, x8
        subs    x1, x1, x10
        ldr     q26, [x29, #1952]
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        bit     v22.16b, v26.16b, v28.16b
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        ldr     q27, [x29, #1968]
        mov     x13, #1
        subs    x14, x1, x12
        bit     v23.16b, v27.16b, v28.16b
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        ldr     q26, [x29, #1984]
        adc     x16, x11, xzr
        adds    x1, x6, x1
        bit     v24.16b, v26.16b, v28.16b
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        ldr     q27, [x29, #2000]
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        adds    x6, x6, x14
        bit     v25.16b, v27.16b, v28.16b
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        add     v29.2d, v29.2d, v31.2d
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        ldr     q26, [x29, #2016]
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        bit     v20.16b, v26.16b, v28.16b
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #112]
        ldr     q27, [x29, #2032]
        stp     x3, x2, [sp, #128]
        stp     x4, x5, [sp, #144]
        ldp     x5, x6, [sp, #160]
        bit     v21.16b, v27.16b, v28.16b
        ldp     x4, x3, [x27]
        subs    x5, x5, x4
        ldr     q26, [x29, #2048]
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [x27, #16]
        bit     v22.16b, v26.16b, v28.16b
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldr     q27, [x29, #2064]
        ldp     x9, x10, [sp, #192]
        ldp     x4, x3, [x27, #32]
        sbcs    x9, x9, x4
        bit     v23.16b, v27.16b, v28.16b
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        ldr     q26, [x29, #2080]
        and     x4, x4, x3
        adds    x5, x5, x4
        bit     v24.16b, v26.16b, v28.16b
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        ldr     q27, [x29, #2096]
        and     x4, x4, x3
        adcs    x7, x7, x4
        bit     v25.16b, v27.16b, v28.16b
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        cmhi    v28.2d, v30.2d, v29.2d
        stp     x5, x6, [sp, #304]
        stp     x7, x8, [sp, #320]
        add     v29.2d, v29.2d, v31.2d
        stp     x9, x10, [sp, #336]
        ldp     x5, x6, [sp, #112]
        ldp     x4, x3, [x27, #48]
        ldr     q26, [x29, #2112]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        bit     v20.16b, v26.16b, v28.16b
        ldp     x7, x8, [sp, #128]
        ldp     x4, x3, [x27, #64]
        sbcs    x7, x7, x4
        ldr     q27, [x29, #2128]
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #144]
        bit     v21.16b, v27.16b, v28.16b
        ldp     x4, x3, [x27, #80]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        ldr     q26, [x29, #2144]
        csetm   x3, lo
        mov     x4, #4294967295
        bit     v22.16b, v26.16b, v28.16b
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        ldr     q27, [x29, #2160]
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        bit     v23.16b, v27.16b, v28.16b
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldr     q26, [x29, #2176]
        adcs    x9, x9, x3
        adc     x10, x10, x3
        stp     x5, x6, [sp, #112]
        bit     v24.16b, v26.16b, v28.16b
        stp     x7, x8, [sp, #128]
        stp     x9, x10, [sp, #144]
        ldr     q27, [x29, #2192]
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
        bit     v25.16b, v27.16b, v28.16b
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x7, x7, x25
        adc     x20, x20, x26
        adds    x22, x6, x21
        add     v29.2d, v29.2d, v31.2d
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        ldr     q26, [x29, #2208]
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        bit     v20.16b, v26.16b, v28.16b
        adds    x13, x13, x21
        adcs    x15, x15, x19
        ldr     q27, [x29, #2224]
        adcs    x8, x16, x8
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        bit     v21.16b, v27.16b, v28.16b
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        ldr     q26, [x29, #2240]
        adc     x16, xzr, x20
        mul     x17, x9, x10
        bit     v22.16b, v26.16b, v28.16b
        umulh   x19, x9, x10
        mul     x20, x9, x11
        umulh   x21, x9, x11
        ldr     q27, [x29, #2256]
        mul     x22, x10, x11
        umulh   x23, x10, x11
        bit     v23.16b, v27.16b, v28.16b
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        ldr     q26, [x29, #2272]
        adds    x17, x17, x17
        adcs    x19, x19, x19
        bit     v24.16b, v26.16b, v28.16b
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        ldr     q27, [x29, #2288]
        mul     x23, x9, x9
        umulh   x9, x9, x9
        bit     v25.16b, v27.16b, v28.16b
        mul     x24, x10, x10
        umulh   x10, x10, x10
        mul     x25, x11, x11
        cmhi    v28.2d, v30.2d, v29.2d
        umulh   x11, x11, x11
        adds    x9, x17, x9
        add     v29.2d, v29.2d, v31.2d
        adcs    x17, x19, x24
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        ldr     q26, [x29, #2304]
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        bit     v20.16b, v26.16b, v28.16b
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        ldr     q27, [x29, #2320]
        sbcs    x4, x4, x19
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        bit     v21.16b, v27.16b, v28.16b
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        ldr     q26, [x29, #2336]
        lsl     x11, x3, #32
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        bit     v22.16b, v26.16b, v28.16b
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        ldr     q27, [x29, #2352]
        lsr     x17, x5, #32
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        bit     v23.16b, v27.16b, v28.16b
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        ldr     q26, [x29, #2368]
        orr     x20, x20, x10, lsl #32
        lsr     x21, x10, #32
        adds    x14, x14, x3
        bit     v24.16b, v26.16b, v28.16b
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        ldr     q27, [x29, #2384]
        adcs    x13, x13, x6
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        bit     v25.16b, v27.16b, v28.16b
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        add     v29.2d, v29.2d, v31.2d
        adcs    x7, x20, x7
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        ldr     q26, [x29, #2400]
        adds    x12, x12, x11
        adcs    x1, x1, x3
        bit     v20.16b, v26.16b, v28.16b
        adcs    x3, x13, x4
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        ldr     q27, [x29, #2416]
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        bit     v21.16b, v27.16b, v28.16b
        adc     x8, x23, xzr
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        ldr     q26, [x29, #2432]
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        bit     v22.16b, v26.16b, v28.16b
        sbcs    x4, x4, x19
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        ldr     q27, [x29, #2448]
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        bit     v23.16b, v27.16b, v28.16b
        lsl     x11, x6, #32
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        ldr     q26, [x29, #2464]
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        bit     v24.16b, v26.16b, v28.16b
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        ldr     q27, [x29, #2480]
        adc     x16, x8, xzr
        sub     x8, x13, x8
        subs    x6, x6, x11
        bit     v25.16b, v27.16b, v28.16b
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        cmhi    v28.2d, v30.2d, v29.2d
        sbcs    x7, x7, xzr
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        add     v29.2d, v29.2d, v31.2d
        mov     x14, #1
        subs    x15, x6, x13
        ldr     q26, [x29, #2496]
        adcs    x13, x11, x13
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        bit     v20.16b, v26.16b, v28.16b
        adc     x17, x12, xzr
        adds    x6, x9, x6
        ldr     q27, [x29, #2512]
        adcs    x11, x10, x11
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        bit     v21.16b, v27.16b, v28.16b
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        ldr     q26, [x29, #2528]
        adds    x9, x9, x15
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        bit     v22.16b, v26.16b, v28.16b
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        ldr     q27, [x29, #2544]
        adcs    x5, x5, xzr
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        bit     v23.16b, v27.16b, v28.16b
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        ldr     q26, [x29, #2560]
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #208]
        bit     v24.16b, v26.16b, v28.16b
        stp     x1, x3, [sp, #224]
        stp     x4, x5, [sp, #240]
        ldp     x3, x4, [sp, #112]
        ldr     q27, [x29, #2576]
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
        bit     v25.16b, v27.16b, v28.16b
        adcs    x8, x8, x23
        adcs    x6, x6, x24
        adcs    x7, x7, x25
        cmhi    v28.2d, v30.2d, v29.2d
        adc     x20, x20, x26
        adds    x22, x6, x21
        add     v29.2d, v29.2d, v31.2d
        adcs    x23, x7, x19
        adcs    x24, x20, x8
        adcs    x6, x6, xzr
        ldr     q26, [x29, #2592]
        adcs    x7, x7, xzr
        adc     x20, x20, xzr
        bit     v20.16b, v26.16b, v28.16b
        adds    x13, x13, x21
        adcs    x15, x15, x19
        adcs    x8, x16, x8
        ldr     q27, [x29, #2608]
        adcs    x3, x3, x22
        adcs    x4, x4, x23
        bit     v21.16b, v27.16b, v28.16b
        adcs    x5, x5, x24
        adcs    x6, x17, x6
        adcs    x7, xzr, x7
        ldr     q26, [x29, #2624]
        adc     x16, xzr, x20
        mul     x17, x9, x10
        umulh   x19, x9, x10
        bit     v22.16b, v26.16b, v28.16b
        mul     x20, x9, x11
        umulh   x21, x9, x11
        ldr     q27, [x29, #2640]
        mul     x22, x10, x11
        umulh   x23, x10, x11
        adds    x19, x19, x20
        bit     v23.16b, v27.16b, v28.16b
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        ldr     q26, [x29, #2656]
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        bit     v24.16b, v26.16b, v28.16b
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        ldr     q27, [x29, #2672]
        mul     x23, x9, x9
        umulh   x9, x9, x9
        mul     x24, x10, x10
        bit     v25.16b, v27.16b, v28.16b
        umulh   x10, x10, x10
        mul     x25, x11, x11
        cmhi    v28.2d, v30.2d, v29.2d
        umulh   x11, x11, x11
        adds    x9, x17, x9
        adcs    x17, x19, x24
        add     v29.2d, v29.2d, v31.2d
        adcs    x10, x20, x10
        adcs    x19, x21, x25
        ldr     q26, [x29, #2688]
        adc     x11, x22, x11
        subs    x13, x13, x23
        sbcs    x9, x15, x9
        bit     v20.16b, v26.16b, v28.16b
        sbcs    x8, x8, x17
        sbcs    x3, x3, x10
        sbcs    x4, x4, x19
        ldr     q27, [x29, #2704]
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        bit     v21.16b, v27.16b, v28.16b
        sbcs    x7, x7, xzr
        sbc     x10, x16, xzr
        lsl     x11, x3, #32
        ldr     q26, [x29, #2720]
        lsr     x15, x3, #32
        orr     x15, x15, x4, lsl #32
        bit     v22.16b, v26.16b, v28.16b
        lsr     x16, x4, #32
        orr     x16, x16, x5, lsl #32
        lsr     x17, x5, #32
        ldr     q27, [x29, #2736]
        orr     x17, x17, x6, lsl #32
        lsr     x19, x6, #32
        bit     v23.16b, v27.16b, v28.16b
        orr     x19, x19, x7, lsl #32
        lsr     x20, x7, #32
        orr     x20, x20, x10, lsl #32
        ldr     q26, [x29, #2752]
        lsr     x21, x10, #32
        adds    x14, x14, x3
        bit     v24.16b, v26.16b, v28.16b
        adcs    x12, x12, x4
        adcs    x1, x1, x5
        adcs    x13, x13, x6
        ldr     q27, [x29, #2768]
        adcs    x9, x9, x7
        adcs    x8, x8, x10
        bit     v25.16b, v27.16b, v28.16b
        adc     x22, xzr, xzr
        adds    x3, x15, x3
        adcs    x4, x16, x4
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x5, x17, x5
        adcs    x6, x19, x6
        adcs    x7, x20, x7
        add     v29.2d, v29.2d, v31.2d
        adcs    x10, x21, x10
        adc     x23, xzr, xzr
        ldr     q26, [x29, #2784]
        adds    x12, x12, x11
        adcs    x1, x1, x3
        adcs    x3, x13, x4
        bit     v20.16b, v26.16b, v28.16b
        adcs    x4, x9, x5
        adcs    x5, x8, x6
        ldr     q27, [x29, #2800]
        adcs    x6, x22, x7
        adcs    x7, x10, xzr
        adc     x8, x23, xzr
        bit     v21.16b, v27.16b, v28.16b
        subs    x9, x14, x11
        sbcs    x10, x12, x15
        ldr     q26, [x29, #2816]
        sbcs    x1, x1, x16
        sbcs    x3, x3, x17
        sbcs    x4, x4, x19
        bit     v22.16b, v26.16b, v28.16b
        sbcs    x5, x5, x20
        sbcs    x6, x6, x21
        ldr     q27, [x29, #2832]
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        lsl     x11, x6, #32
        bit     v23.16b, v27.16b, v28.16b
        lsr     x12, x6, #32
        orr     x12, x12, x7, lsl #32
        ldr     q26, [x29, #2848]
        lsr     x13, x7, #32
        orr     x13, x13, x8, lsl #32
        adds    x14, x7, x11
        bit     v24.16b, v26.16b, v28.16b
        adcs    x15, x6, x12
        adcs    x7, x7, x13
        adc     x16, x8, xzr
        ldr     q27, [x29, #2864]
        sub     x8, x13, x8
        subs    x6, x6, x11
        bit     v25.16b, v27.16b, v28.16b
        sbcs    x11, x14, x12
        sbcs    x8, x15, x8
        sbcs    x7, x7, xzr
        cmhi    v28.2d, v30.2d, v29.2d
        sbc     x12, x16, xzr
        mov     x13, #0xffffffff
        add     v29.2d, v29.2d, v31.2d
        mov     x14, #1
        subs    x15, x6, x13
        adcs    x13, x11, x13
        ldr     q26, [x29, #2880]
        adcs    x14, x8, x14
        adcs    x16, x7, xzr
        bit     v20.16b, v26.16b, v28.16b
        adc     x17, x12, xzr
        adds    x6, x9, x6
        adcs    x11, x10, x11
        ldr     q27, [x29, #2896]
        adcs    x8, x1, x8
        adcs    x7, x3, x7
        bit     v21.16b, v27.16b, v28.16b
        adcs    x12, x4, x12
        adc     x19, x5, xzr
        adds    x9, x9, x15
        ldr     q26, [x29, #2912]
        adcs    x10, x10, x13
        adcs    x1, x1, x14
        bit     v22.16b, v26.16b, v28.16b
        adcs    x3, x3, x16
        adcs    x4, x4, x17
        adcs    x5, x5, xzr
        ldr     q27, [x29, #2928]
        csel    x6, x9, x6, cs
        csel    x9, x10, x11, cs
        bit     v23.16b, v27.16b, v28.16b
        csel    x1, x1, x8, cs
        csel    x3, x3, x7, cs
        csel    x4, x4, x12, cs
        ldr     q26, [x29, #2944]
        csel    x5, x5, x19, cs
        stp     x6, x9, [sp, #64]
        stp     x1, x3, [sp, #80]
        bit     v24.16b, v26.16b, v28.16b
        stp     x4, x5, [sp, #96]
        ldp     x3, x4, [sp, #208]
        ldr     q27, [x29, #2960]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldp     x9, x10, [x27]
        bit     v25.16b, v27.16b, v28.16b
        ldp     x11, x12, [x27, #16]
        ldp     x13, x14, [x27, #32]
        cmhi    v28.2d, v30.2d, v29.2d
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        add     v29.2d, v29.2d, v31.2d
        csetm   x6, cc
        eor     x3, x3, x6
        ldr     q26, [x29, #2976]
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        bit     v20.16b, v26.16b, v28.16b
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        ldr     q27, [x29, #2992]
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        bit     v21.16b, v27.16b, v28.16b
        csetm   x10, cc
        eor     x7, x7, x10
        ldr     q26, [x29, #3008]
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        bit     v22.16b, v26.16b, v28.16b
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        eor     x6, x6, x10
        ldr     q27, [x29, #3024]
        mul     x10, x3, x7
        mul     x11, x4, x8
        bit     v23.16b, v27.16b, v28.16b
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
        ldr     q26, [x29, #3040]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        bit     v24.16b, v26.16b, v28.16b
        adc     x14, x16, xzr
        adds    x15, x11, x9
        adcs    x16, x13, x11
        ldr     q27, [x29, #3056]
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        bit     v25.16b, v27.16b, v28.16b
        adds    x16, x16, x9
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        cmhi    v28.2d, v30.2d, v29.2d
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        add     v29.2d, v29.2d, v31.2d
        ldp     x20, x21, [x27, #24]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        ldr     q26, [x29, #3072]
        csetm   x19, cc
        subs    x20, x21, x20
        bit     v20.16b, v26.16b, v28.16b
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        ldr     q27, [x29, #3088]
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        bit     v21.16b, v27.16b, v28.16b
        cmn     x19, #1
        adcs    x15, x15, x20
        ldr     q26, [x29, #3104]
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        bit     v22.16b, v26.16b, v28.16b
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     q27, [x29, #3120]
        ldr     x19, [sp, #248]
        ldr     x20, [x27, #24]
        ldr     x21, [x27, #40]
        bit     v23.16b, v27.16b, v28.16b
        subs    x17, x17, x19
        cneg    x17, x17, cc
        ldr     q26, [x29, #3136]
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        bit     v24.16b, v26.16b, v28.16b
        mul     x21, x17, x20
        umulh   x17, x17, x20
        ldr     q27, [x29, #3152]
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        bit     v25.16b, v27.16b, v28.16b
        cmn     x19, #1
        adcs    x16, x16, x20
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        add     v29.2d, v29.2d, v31.2d
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [x27, #32]
        subs    x1, x1, x17
        ldr     q26, [x29, #3168]
        cneg    x1, x1, cc
        csetm   x17, cc
        bit     v20.16b, v26.16b, v28.16b
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        ldr     q27, [x29, #3184]
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        bit     v21.16b, v27.16b, v28.16b
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmn     x2, #1
        ldr     q26, [x29, #3200]
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        bit     v22.16b, v26.16b, v28.16b
        adc     x2, x14, x2
        adds    x13, x11, x9
        adcs    x14, x1, x15
        ldr     q27, [x29, #3216]
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        bit     v23.16b, v27.16b, v28.16b
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        ldr     q26, [x29, #3232]
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        bit     v24.16b, v26.16b, v28.16b
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        ldr     q27, [x29, #3248]
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        adc     x2, x6, x2
        bit     v25.16b, v27.16b, v28.16b
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        cmhi    v28.2d, v30.2d, v29.2d
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        add     v29.2d, v29.2d, v31.2d
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        ldr     q26, [x29, #3264]
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        bit     v20.16b, v26.16b, v28.16b
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        ldr     q27, [x29, #3280]
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x6, x6, x3
        bit     v21.16b, v27.16b, v28.16b
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        ldr     q26, [x29, #3296]
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        bit     v22.16b, v26.16b, v28.16b
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        ldr     q27, [x29, #3312]
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        bit     v23.16b, v27.16b, v28.16b
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        ldr     q26, [x29, #3328]
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        bit     v24.16b, v26.16b, v28.16b
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        ldr     q27, [x29, #3344]
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        bit     v25.16b, v27.16b, v28.16b
        adc     x8, x22, xzr
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        cmhi    v28.2d, v30.2d, v29.2d
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        add     v29.2d, v29.2d, v31.2d
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        ldr     q26, [x29, #3360]
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        bit     v20.16b, v26.16b, v28.16b
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        ldr     q27, [x29, #3376]
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        bit     v21.16b, v27.16b, v28.16b
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        ldr     q26, [x29, #3392]
        adc     x15, x8, xzr
        sub     x8, x12, x8
        bit     v22.16b, v26.16b, v28.16b
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        ldr     q27, [x29, #3408]
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        bit     v23.16b, v27.16b, v28.16b
        mov     x13, #1
        subs    x14, x1, x12
        ldr     q26, [x29, #3424]
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        bit     v24.16b, v26.16b, v28.16b
        adc     x16, x11, xzr
        adds    x1, x6, x1
        ldr     q27, [x29, #3440]
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        bit     v25.16b, v27.16b, v28.16b
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        cmhi    v28.2d, v30.2d, v29.2d
        adds    x6, x6, x14
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        add     v29.2d, v29.2d, v31.2d
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        ldr     q26, [x29, #3456]
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        bit     v20.16b, v26.16b, v28.16b
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        ldr     q27, [x29, #3472]
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #256]
        bit     v21.16b, v27.16b, v28.16b
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        ldp     x3, x4, [sp, #208]
        ldr     q26, [x29, #3488]
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        bit     v22.16b, v26.16b, v28.16b
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #192]
        ldr     q27, [x29, #3504]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        bit     v23.16b, v27.16b, v28.16b
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        ldr     q26, [x29, #3520]
        eor     x4, x4, x6
        eor     x5, x5, x6
        bit     v24.16b, v26.16b, v28.16b
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        ldr     q27, [x29, #3536]
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        bit     v25.16b, v27.16b, v28.16b
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        cmhi    v28.2d, v30.2d, v29.2d
        eor     x8, x8, x10
        eor     x9, x9, x10
        add     v29.2d, v29.2d, v31.2d
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        ldr     q26, [x29, #3552]
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        bit     v20.16b, v26.16b, v28.16b
        mul     x12, x5, x9
        umulh   x13, x3, x7
        ldr     q27, [x29, #3568]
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
        bit     v21.16b, v27.16b, v28.16b
        adc     x14, x16, xzr
        adds    x15, x11, x9
        ldr     q26, [x29, #3584]
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        bit     v22.16b, v26.16b, v28.16b
        adds    x16, x16, x9
        adcs    x11, x17, x11
        ldr     q27, [x29, #3600]
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        bit     v23.16b, v27.16b, v28.16b
        ldp     x20, x21, [sp, #184]
        subs    x17, x17, x19
        ldr     q26, [x29, #3616]
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        bit     v24.16b, v26.16b, v28.16b
        cneg    x20, x20, cc
        mul     x21, x17, x20
        ldr     q27, [x29, #3632]
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        bit     v25.16b, v27.16b, v28.16b
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        add     v29.2d, v29.2d, v31.2d
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        ldr     q26, [x29, #3648]
        ldr     x19, [sp, #248]
        ldr     x20, [sp, #184]
        bit     v20.16b, v26.16b, v28.16b
        ldr     x21, [sp, #200]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        ldr     q27, [x29, #3664]
        csetm   x19, cc
        subs    x20, x21, x20
        bit     v21.16b, v27.16b, v28.16b
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        ldr     q26, [x29, #3680]
        cinv    x19, x19, cc
        eor     x17, x17, x19
        bit     v22.16b, v26.16b, v28.16b
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        ldr     q27, [x29, #3696]
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        bit     v23.16b, v27.16b, v28.16b
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [sp, #192]
        ldr     q26, [x29, #3712]
        subs    x1, x1, x17
        cneg    x1, x1, cc
        bit     v24.16b, v26.16b, v28.16b
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        ldr     q27, [x29, #3728]
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        bit     v25.16b, v27.16b, v28.16b
        eor     x1, x1, x2
        eor     x17, x19, x2
        cmhi    v28.2d, v30.2d, v29.2d
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        add     v29.2d, v29.2d, v31.2d
        adc     x2, x14, x2
        adds    x13, x11, x9
        ldr     q26, [x29, #3744]
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        bit     v20.16b, v26.16b, v28.16b
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        ldr     q27, [x29, #3760]
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        bit     v21.16b, v27.16b, v28.16b
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        ldr     q26, [x29, #3776]
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        bit     v22.16b, v26.16b, v28.16b
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     q27, [x29, #3792]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        bit     v23.16b, v27.16b, v28.16b
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        ldr     q26, [x29, #3808]
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        bit     v24.16b, v26.16b, v28.16b
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        ldr     q27, [x29, #3824]
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        bit     v25.16b, v27.16b, v28.16b
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        add     v29.2d, v29.2d, v31.2d
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        ldr     q26, [x29, #3840]
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        bit     v20.16b, v26.16b, v28.16b
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        ldr     q27, [x29, #3856]
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        bit     v21.16b, v27.16b, v28.16b
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        ldr     q26, [x29, #3872]
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        bit     v22.16b, v26.16b, v28.16b
        adc     x8, x22, xzr
        subs    x6, x6, x13
        ldr     q27, [x29, #3888]
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        bit     v23.16b, v27.16b, v28.16b
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        ldr     q26, [x29, #3904]
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        bit     v24.16b, v26.16b, v28.16b
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        ldr     q27, [x29, #3920]
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        bit     v25.16b, v27.16b, v28.16b
        adds    x13, x2, x10
        adcs    x14, x1, x11
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        add     v29.2d, v29.2d, v31.2d
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        ldr     q26, [x29, #3936]
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        bit     v20.16b, v26.16b, v28.16b
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        ldr     q27, [x29, #3952]
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        bit     v21.16b, v27.16b, v28.16b
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        ldr     q26, [x29, #3968]
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        bit     v22.16b, v26.16b, v28.16b
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        ldr     q27, [x29, #3984]
        adds    x6, x6, x14
        adcs    x9, x9, x12
        bit     v23.16b, v27.16b, v28.16b
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        ldr     q26, [x29, #4000]
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        bit     v24.16b, v26.16b, v28.16b
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        ldr     q27, [x29, #4016]
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        bit     v25.16b, v27.16b, v28.16b
        stp     x1, x6, [sp, #160]
        stp     x3, x2, [sp, #176]
        stp     x4, x5, [sp, #192]
        cmhi    v28.2d, v30.2d, v29.2d
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        add     v29.2d, v29.2d, v31.2d
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldr     q26, [x29, #4032]
        ldp     x4, x3, [sp, #272]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        bit     v20.16b, v26.16b, v28.16b
        ldp     x9, x10, [sp, #96]
        ldp     x4, x3, [sp, #288]
        ldr     q27, [x29, #4048]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        bit     v21.16b, v27.16b, v28.16b
        mov     x4, #4294967295
        and     x4, x4, x3
        ldr     q26, [x29, #4064]
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        bit     v22.16b, v26.16b, v28.16b
        mov     x4, #-2
        and     x4, x4, x3
        ldr     q27, [x29, #4080]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        bit     v23.16b, v27.16b, v28.16b
        adc     x10, x10, x3
        stp     x5, x6, [sp, #64]
        ldr     q26, [x29, #4096]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldp     x5, x6, [sp, #160]
        bit     v24.16b, v26.16b, v28.16b
        ldp     x4, x3, [sp, #256]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldr     q27, [x29, #4112]
        ldp     x7, x8, [sp, #176]
        ldp     x4, x3, [sp, #272]
        bit     v25.16b, v27.16b, v28.16b
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #192]
        cmhi    v28.2d, v30.2d, v29.2d
        ldp     x4, x3, [sp, #288]
        sbcs    x9, x9, x4
        add     v29.2d, v29.2d, v31.2d
        sbcs    x10, x10, x3
        csetm   x3, lo
        mov     x4, #4294967295
        ldr     q26, [x29, #4128]
        and     x4, x4, x3
        adds    x5, x5, x4
        bit     v20.16b, v26.16b, v28.16b
        eor     x4, x4, x3
        adcs    x6, x6, x4
        mov     x4, #-2
        ldr     q27, [x29, #4144]
        and     x4, x4, x3
        adcs    x7, x7, x4
        bit     v21.16b, v27.16b, v28.16b
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        adc     x10, x10, x3
        ldr     q26, [x29, #4160]
        stp     x5, x6, [sp, #208]
        stp     x7, x8, [sp, #224]
        bit     v22.16b, v26.16b, v28.16b
        stp     x9, x10, [sp, #240]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldr     q27, [x29, #4176]
        ldp     x7, x8, [sp, #336]
        ldp     x9, x10, [x27, #96]
        bit     v23.16b, v27.16b, v28.16b
        ldp     x11, x12, [x27, #112]
        ldp     x13, x14, [x27, #128]
        subs    x3, x6, x3
        ldr     q26, [x29, #4192]
        sbcs    x4, x7, x4
        sbcs    x5, x8, x5
        csetm   x6, cc
        bit     v24.16b, v26.16b, v28.16b
        eor     x3, x3, x6
        eor     x4, x4, x6
        ldr     q27, [x29, #4208]
        eor     x5, x5, x6
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        bit     v25.16b, v27.16b, v28.16b
        sbc     x5, x5, x6
        subs    x7, x9, x12
        cmhi    v28.2d, v30.2d, v29.2d
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        csetm   x10, cc
        add     v29.2d, v29.2d, v31.2d
        eor     x7, x7, x10
        eor     x8, x8, x10
        ldr     q26, [x29, #4224]
        eor     x9, x9, x10
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        bit     v20.16b, v26.16b, v28.16b
        sbc     x9, x9, x10
        eor     x6, x6, x10
        ldr     q27, [x29, #4240]
        mul     x10, x3, x7
        mul     x11, x4, x8
        mul     x12, x5, x9
        bit     v21.16b, v27.16b, v28.16b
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
        ldr     q26, [x29, #4256]
        adds    x11, x11, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        bit     v22.16b, v26.16b, v28.16b
        adds    x15, x11, x9
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        ldr     q27, [x29, #4272]
        adc     x19, x14, xzr
        adds    x16, x16, x9
        bit     v23.16b, v27.16b, v28.16b
        adcs    x11, x17, x11
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldr     q26, [x29, #4288]
        ldp     x17, x19, [sp, #328]
        ldp     x20, x21, [x27, #120]
        bit     v24.16b, v26.16b, v28.16b
        subs    x17, x17, x19
        cneg    x17, x17, cc
        csetm   x19, cc
        ldr     q27, [x29, #4304]
        subs    x20, x21, x20
        cneg    x20, x20, cc
        bit     v25.16b, v27.16b, v28.16b
        mul     x21, x17, x20
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        cmhi    v28.2d, v30.2d, v29.2d
        eor     x17, x17, x19
        eor     x20, x21, x19
        add     v29.2d, v29.2d, v31.2d
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        ldr     q26, [x29, #4320]
        adcs    x11, x11, x19
        adcs    x13, x13, x19
        bit     v20.16b, v26.16b, v28.16b
        adc     x14, x14, x19
        ldr     x17, [sp, #328]
        ldr     x19, [sp, #344]
        ldr     q27, [x29, #4336]
        ldr     x20, [x27, #120]
        ldr     x21, [x27, #136]
        subs    x17, x17, x19
        bit     v21.16b, v27.16b, v28.16b
        cneg    x17, x17, cc
        csetm   x19, cc
        ldr     q26, [x29, #4352]
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x17, x20
        bit     v22.16b, v26.16b, v28.16b
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        ldr     q27, [x29, #4368]
        eor     x17, x17, x19
        eor     x20, x21, x19
        cmn     x19, #1
        bit     v23.16b, v27.16b, v28.16b
        adcs    x16, x16, x20
        adcs    x11, x11, x17
        ldr     q26, [x29, #4384]
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #336]
        bit     v24.16b, v26.16b, v28.16b
        ldp     x2, x19, [x27, #128]
        subs    x1, x1, x17
        ldr     q27, [x29, #4400]
        cneg    x1, x1, cc
        csetm   x17, cc
        subs    x2, x19, x2
        bit     v25.16b, v27.16b, v28.16b
        cneg    x2, x2, cc
        mul     x19, x1, x2
        cmhi    v28.2d, v30.2d, v29.2d
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        eor     x1, x1, x2
        add     v29.2d, v29.2d, v31.2d
        eor     x17, x19, x2
        cmn     x2, #1
        adcs    x11, x11, x17
        ldr     q26, [x29, #4416]
        adcs    x1, x13, x1
        adc     x2, x14, x2
        bit     v20.16b, v26.16b, v28.16b
        adds    x13, x11, x9
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        ldr     q27, [x29, #4432]
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        bit     v21.16b, v27.16b, v28.16b
        adc     x2, x2, xzr
        adds    x7, x7, x9
        adcs    x9, x10, x15
        ldr     q26, [x29, #4448]
        adcs    x10, x12, x16
        adcs    x3, x3, x13
        bit     v22.16b, v26.16b, v28.16b
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        ldr     q27, [x29, #4464]
        adcs    x1, x6, x1
        adc     x2, x6, x2
        bit     v23.16b, v27.16b, v28.16b
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        ldr     q26, [x29, #4480]
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        bit     v24.16b, v26.16b, v28.16b
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        ldr     q27, [x29, #4496]
        orr     x16, x16, x8, lsl #32
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        bit     v25.16b, v27.16b, v28.16b
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        cmhi    v28.2d, v30.2d, v29.2d
        lsr     x20, x2, #32
        adds    x6, x6, x3
        adcs    x11, x11, x4
        add     v29.2d, v29.2d, v31.2d
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        ldr     q26, [x29, #4512]
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        bit     v20.16b, v26.16b, v28.16b
        adds    x3, x14, x3
        adcs    x4, x15, x4
        ldr     q27, [x29, #4528]
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        bit     v21.16b, v27.16b, v28.16b
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        ldr     q26, [x29, #4544]
        adds    x11, x11, x13
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        bit     v22.16b, v26.16b, v28.16b
        adcs    x5, x9, x5
        adcs    x7, x10, x8
        ldr     q27, [x29, #4560]
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        bit     v23.16b, v27.16b, v28.16b
        subs    x6, x6, x13
        sbcs    x9, x11, x14
        ldr     q26, [x29, #4576]
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        bit     v24.16b, v26.16b, v28.16b
        sbcs    x7, x7, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        ldr     q27, [x29, #4592]
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        bit     v25.16b, v27.16b, v28.16b
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        cmhi    v28.2d, v30.2d, v29.2d
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        add     v29.2d, v29.2d, v31.2d
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        ldr     q26, [x29, #4608]
        sub     x8, x12, x8
        subs    x1, x1, x10
        bit     v20.16b, v26.16b, v28.16b
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        ldr     q27, [x29, #4624]
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        bit     v21.16b, v27.16b, v28.16b
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        ldr     q26, [x29, #4640]
        adcs    x13, x8, x13
        adcs    x15, x2, xzr
        bit     v22.16b, v26.16b, v28.16b
        adc     x16, x11, xzr
        adds    x1, x6, x1
        adcs    x10, x9, x10
        ldr     q27, [x29, #4656]
        adcs    x8, x3, x8
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        bit     v23.16b, v27.16b, v28.16b
        adc     x17, x7, xzr
        adds    x6, x6, x14
        ldr     q26, [x29, #4672]
        adcs    x9, x9, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        bit     v24.16b, v26.16b, v28.16b
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        ldr     q27, [x29, #4688]
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        bit     v25.16b, v27.16b, v28.16b
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        cmhi    v28.2d, v30.2d, v29.2d
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #304]
        stp     x3, x2, [sp, #320]
        add     v29.2d, v29.2d, v31.2d
        stp     x4, x5, [sp, #336]
        ldp     x5, x6, [sp, #64]
        ldr     q26, [x29, #4704]
        ldp     x4, x3, [sp, #160]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        bit     v20.16b, v26.16b, v28.16b
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #176]
        ldr     q27, [x29, #4720]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #96]
        bit     v21.16b, v27.16b, v28.16b
        ldp     x4, x3, [sp, #192]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        ldr     q26, [x29, #4736]
        csetm   x3, lo
        mov     x4, #4294967295
        bit     v22.16b, v26.16b, v28.16b
        and     x4, x4, x3
        adds    x5, x5, x4
        eor     x4, x4, x3
        ldr     q27, [x29, #4752]
        adcs    x6, x6, x4
        mov     x4, #-2
        bit     v23.16b, v27.16b, v28.16b
        and     x4, x4, x3
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        ldr     q26, [x29, #4768]
        adcs    x9, x9, x3
        adc     x10, x10, x3
        bit     v24.16b, v26.16b, v28.16b
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        stp     x9, x10, [sp, #96]
        ldr     q27, [x29, #4784]
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #64]
        bit     v25.16b, v27.16b, v28.16b
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        cmhi    v28.2d, v30.2d, v29.2d
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        add     v29.2d, v29.2d, v31.2d
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #96]
        ldr     q26, [x29, #4800]
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        csetm   x3, lo
        bit     v20.16b, v26.16b, v28.16b
        mov     x4, #4294967295
        and     x4, x4, x3
        ldr     q27, [x29, #4816]
        adds    x5, x5, x4
        eor     x4, x4, x3
        adcs    x6, x6, x4
        bit     v21.16b, v27.16b, v28.16b
        mov     x4, #-2
        and     x4, x4, x3
        ldr     q26, [x29, #4832]
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        bit     v22.16b, v26.16b, v28.16b
        adc     x10, x10, x3
        stp     x5, x6, [sp, #256]
        ldr     q27, [x29, #4848]
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x3, x4, [sp, #208]
        bit     v23.16b, v27.16b, v28.16b
        ldp     x5, x6, [sp, #224]
        ldp     x7, x8, [sp, #240]
        ldr     q26, [x29, #4864]
        ldp     x9, x10, [x27, #48]
        ldp     x11, x12, [x27, #64]
        ldp     x13, x14, [x27, #80]
        bit     v24.16b, v26.16b, v28.16b
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        ldr     q27, [x29, #4880]
        sbcs    x5, x8, x5
        csetm   x6, cc
        eor     x3, x3, x6
        bit     v25.16b, v27.16b, v28.16b
        eor     x4, x4, x6
        eor     x5, x5, x6
        subs    x3, x3, x6
        cmhi    v28.2d, v30.2d, v29.2d
        sbcs    x4, x4, x6
        sbc     x5, x5, x6
        add     v29.2d, v29.2d, v31.2d
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        sbcs    x9, x11, x14
        ldr     q26, [x29, #4896]
        csetm   x10, cc
        eor     x7, x7, x10
        bit     v20.16b, v26.16b, v28.16b
        eor     x8, x8, x10
        eor     x9, x9, x10
        subs    x7, x7, x10
        ldr     q27, [x29, #4912]
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        bit     v21.16b, v27.16b, v28.16b
        eor     x6, x6, x10
        mul     x10, x3, x7
        mul     x11, x4, x8
        ldr     q26, [x29, #4928]
        mul     x12, x5, x9
        umulh   x13, x3, x7
        bit     v22.16b, v26.16b, v28.16b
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
        ldr     q27, [x29, #4944]
        adc     x14, x16, xzr
        adds    x15, x11, x9
        bit     v23.16b, v27.16b, v28.16b
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        adc     x19, x14, xzr
        ldr     q26, [x29, #4960]
        adds    x16, x16, x9
        adcs    x11, x17, x11
        bit     v24.16b, v26.16b, v28.16b
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldp     x17, x19, [sp, #232]
        ldr     q27, [x29, #4976]
        ldp     x20, x21, [x27, #72]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        bit     v25.16b, v27.16b, v28.16b
        csetm   x19, cc
        subs    x20, x21, x20
        cmhi    v28.2d, v30.2d, v29.2d
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        add     v29.2d, v29.2d, v31.2d
        cinv    x19, x19, cc
        eor     x17, x17, x19
        ldr     q26, [x29, #4992]
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        bit     v20.16b, v26.16b, v28.16b
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        ldr     q27, [x29, #5008]
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     x17, [sp, #232]
        bit     v21.16b, v27.16b, v28.16b
        ldr     x19, [sp, #248]
        ldr     x20, [x27, #72]
        ldr     q26, [x29, #5024]
        ldr     x21, [x27, #88]
        subs    x17, x17, x19
        cneg    x17, x17, cc
        bit     v22.16b, v26.16b, v28.16b
        csetm   x19, cc
        subs    x20, x21, x20
        ldr     q27, [x29, #5040]
        cneg    x20, x20, cc
        mul     x21, x17, x20
        umulh   x17, x17, x20
        bit     v23.16b, v27.16b, v28.16b
        cinv    x19, x19, cc
        eor     x17, x17, x19
        eor     x20, x21, x19
        ldr     q26, [x29, #5056]
        cmn     x19, #1
        adcs    x16, x16, x20
        bit     v24.16b, v26.16b, v28.16b
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        adc     x14, x14, x19
        ldr     q27, [x29, #5072]
        ldp     x1, x17, [sp, #240]
        ldp     x2, x19, [x27, #80]
        bit     v25.16b, v27.16b, v28.16b
        subs    x1, x1, x17
        cneg    x1, x1, cc
        csetm   x17, cc
        cmhi    v28.2d, v30.2d, v29.2d
        subs    x2, x19, x2
        cneg    x2, x2, cc
        add     v29.2d, v29.2d, v31.2d
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x17, cc
        ldr     q26, [x29, #5088]
        eor     x1, x1, x2
        eor     x17, x19, x2
        bit     v20.16b, v26.16b, v28.16b
        cmn     x2, #1
        adcs    x11, x11, x17
        adcs    x1, x13, x1
        ldr     q27, [x29, #5104]
        adc     x2, x14, x2
        adds    x13, x11, x9
        bit     v21.16b, v27.16b, v28.16b
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        adcs    x11, x11, xzr
        ldr     q26, [x29, #5120]
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x7, x7, x9
        bit     v22.16b, v26.16b, v28.16b
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        ldr     q27, [x29, #5136]
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x5, x5, x17
        bit     v23.16b, v27.16b, v28.16b
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        ldr     q26, [x29, #5152]
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        ldr     x12, [sp, #48]
        bit     v24.16b, v26.16b, v28.16b
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        ldr     q27, [x29, #5168]
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        bit     v25.16b, v27.16b, v28.16b
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        cmhi    v28.2d, v30.2d, v29.2d
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        add     v29.2d, v29.2d, v31.2d
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        ldr     q26, [x29, #5184]
        adds    x6, x6, x3
        adcs    x11, x11, x4
        adcs    x12, x12, x5
        bit     v20.16b, v26.16b, v28.16b
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        adcs    x10, x10, x2
        ldr     q27, [x29, #5200]
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        bit     v21.16b, v27.16b, v28.16b
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x8, x17, x8
        ldr     q26, [x29, #5216]
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        bit     v22.16b, v26.16b, v28.16b
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        adcs    x3, x12, x3
        ldr     q27, [x29, #5232]
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        bit     v23.16b, v27.16b, v28.16b
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        ldr     q26, [x29, #5248]
        adc     x8, x22, xzr
        subs    x6, x6, x13
        bit     v24.16b, v26.16b, v28.16b
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        ldr     q27, [x29, #5264]
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        bit     v25.16b, v27.16b, v28.16b
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x8, x8, xzr
        cmhi    v28.2d, v30.2d, v29.2d
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        add     v29.2d, v29.2d, v31.2d
        lsr     x12, x2, #32
        orr     x12, x12, x8, lsl #32
        ldr     q26, [x29, #5280]
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        bit     v20.16b, v26.16b, v28.16b
        adc     x15, x8, xzr
        sub     x8, x12, x8
        ldr     q27, [x29, #5296]
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x8, x14, x8
        bit     v21.16b, v27.16b, v28.16b
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        ldr     q26, [x29, #5312]
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        bit     v22.16b, v26.16b, v28.16b
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        ldr     q27, [x29, #5328]
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x6, x1
        bit     v23.16b, v27.16b, v28.16b
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        ldr     q26, [x29, #5344]
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x7, xzr
        bit     v24.16b, v26.16b, v28.16b
        adds    x6, x6, x14
        adcs    x9, x9, x12
        ldr     q27, [x29, #5360]
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        bit     v25.16b, v27.16b, v28.16b
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        csel    x6, x9, x10, cs
        cmhi    v28.2d, v30.2d, v29.2d
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        add     v29.2d, v29.2d, v31.2d
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        stp     x1, x6, [sp, #208]
        ldr     q26, [x29, #5376]
        stp     x3, x2, [sp, #224]
        stp     x4, x5, [sp, #240]
        bit     v20.16b, v26.16b, v28.16b
        ldp     x3, x4, [sp, #112]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #144]
        ldr     q27, [x29, #5392]
        ldp     x9, x10, [sp, #256]
        ldp     x11, x12, [sp, #272]
        bit     v21.16b, v27.16b, v28.16b
        ldp     x13, x14, [sp, #288]
        subs    x3, x6, x3
        sbcs    x4, x7, x4
        ldr     q26, [x29, #5408]
        sbcs    x5, x8, x5
        csetm   x6, cc
        bit     v22.16b, v26.16b, v28.16b
        eor     x3, x3, x6
        eor     x4, x4, x6
        eor     x5, x5, x6
        ldr     q27, [x29, #5424]
        subs    x3, x3, x6
        sbcs    x4, x4, x6
        bit     v23.16b, v27.16b, v28.16b
        sbc     x5, x5, x6
        subs    x7, x9, x12
        sbcs    x8, x10, x13
        ldr     q26, [x29, #5440]
        sbcs    x9, x11, x14
        csetm   x10, cc
        eor     x7, x7, x10
        bit     v24.16b, v26.16b, v28.16b
        eor     x8, x8, x10
        eor     x9, x9, x10
        ldr     q27, [x29, #5456]
        subs    x7, x7, x10
        sbcs    x8, x8, x10
        sbc     x9, x9, x10
        bit     v25.16b, v27.16b, v28.16b
        eor     x6, x6, x10
        mul     x10, x3, x7
        cmhi    v28.2d, v30.2d, v29.2d
        mul     x11, x4, x8
        mul     x12, x5, x9
        umulh   x13, x3, x7
        add     v29.2d, v29.2d, v31.2d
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
        ldr     q26, [x29, #5472]
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x15, x11, x9
        bit     v20.16b, v26.16b, v28.16b
        adcs    x16, x13, x11
        adcs    x17, x14, x13
        ldr     q27, [x29, #5488]
        adc     x19, x14, xzr
        adds    x16, x16, x9
        adcs    x11, x17, x11
        bit     v21.16b, v27.16b, v28.16b
        adcs    x13, x19, x13
        adc     x14, x14, xzr
        ldr     q26, [x29, #5504]
        ldp     x17, x19, [sp, #136]
        ldp     x20, x21, [sp, #280]
        subs    x17, x17, x19
        bit     v22.16b, v26.16b, v28.16b
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        ldr     q27, [x29, #5520]
        cneg    x20, x20, cc
        mul     x21, x17, x20
        bit     v23.16b, v27.16b, v28.16b
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        ldr     q26, [x29, #5536]
        eor     x20, x21, x19
        cmn     x19, #1
        bit     v24.16b, v26.16b, v28.16b
        adcs    x15, x15, x20
        adcs    x16, x16, x17
        adcs    x11, x11, x19
        ldr     q27, [x29, #5552]
        adcs    x13, x13, x19
        adc     x14, x14, x19
        bit     v25.16b, v27.16b, v28.16b
        ldr     x17, [sp, #136]
        ldr     x19, [sp, #152]
        ldr     x20, [sp, #280]
        cmhi    v28.2d, v30.2d, v29.2d
        ldr     x21, [sp, #296]
        subs    x17, x17, x19
        add     v29.2d, v29.2d, v31.2d
        cneg    x17, x17, cc
        csetm   x19, cc
        subs    x20, x21, x20
        ldr     q26, [x29, #5568]
        cneg    x20, x20, cc
        mul     x21, x17, x20
        bit     v20.16b, v26.16b, v28.16b
        umulh   x17, x17, x20
        cinv    x19, x19, cc
        eor     x17, x17, x19
        ldr     q27, [x29, #5584]
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x16, x16, x20
        bit     v21.16b, v27.16b, v28.16b
        adcs    x11, x11, x17
        adcs    x13, x13, x19
        ldr     q26, [x29, #5600]
        adc     x14, x14, x19
        ldp     x1, x17, [sp, #144]
        ldp     x2, x19, [sp, #288]
        bit     v22.16b, v26.16b, v28.16b
        subs    x1, x1, x17
        cneg    x1, x1, cc
        ldr     q27, [x29, #5616]
        csetm   x17, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        bit     v23.16b, v27.16b, v28.16b
        mul     x19, x1, x2
        umulh   x1, x1, x2
        ldr     q26, [x29, #5632]
        cinv    x2, x17, cc
        eor     x1, x1, x2
        eor     x17, x19, x2
        bit     v24.16b, v26.16b, v28.16b
        cmn     x2, #1
        adcs    x11, x11, x17
        ldr     q27, [x29, #5648]
        adcs    x1, x13, x1
        adc     x2, x14, x2
        adds    x13, x11, x9
        bit     v25.16b, v27.16b, v28.16b
        adcs    x14, x1, x15
        adcs    x17, x2, x16
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x11, x11, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        add     v29.2d, v29.2d, v31.2d
        adds    x7, x7, x9
        adcs    x9, x10, x15
        adcs    x10, x12, x16
        ldr     q26, [x29, #5664]
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        bit     v20.16b, v26.16b, v28.16b
        adcs    x5, x5, x17
        adcs    x8, x8, x11
        adcs    x1, x6, x1
        ldr     q27, [x29, #5680]
        adc     x2, x6, x2
        ldp     x6, x11, [sp, #32]
        bit     v21.16b, v27.16b, v28.16b
        ldr     x12, [sp, #48]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        ldr     q26, [x29, #5696]
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        bit     v22.16b, v26.16b, v28.16b
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x8, lsl #32
        ldr     q27, [x29, #5712]
        lsr     x17, x8, #32
        orr     x17, x17, x1, lsl #32
        bit     v23.16b, v27.16b, v28.16b
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        ldr     q26, [x29, #5728]
        adds    x6, x6, x3
        adcs    x11, x11, x4
        bit     v24.16b, v26.16b, v28.16b
        adcs    x12, x12, x5
        adcs    x7, x7, x8
        adcs    x9, x9, x1
        ldr     q27, [x29, #5744]
        adcs    x10, x10, x2
        adc     x21, xzr, xzr
        bit     v25.16b, v27.16b, v28.16b
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        cmhi    v28.2d, v30.2d, v29.2d
        adcs    x8, x17, x8
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        add     v29.2d, v29.2d, v31.2d
        adc     x22, xzr, xzr
        adds    x11, x11, x13
        ldr     q26, [x29, #5760]
        adcs    x3, x12, x3
        adcs    x4, x7, x4
        adcs    x5, x9, x5
        bit     v20.16b, v26.16b, v28.16b
        adcs    x7, x10, x8
        adcs    x1, x21, x1
        ldr     q27, [x29, #5776]
        adcs    x2, x2, xzr
        adc     x8, x22, xzr
        subs    x6, x6, x13
        bit     v21.16b, v27.16b, v28.16b
        sbcs    x9, x11, x14
        sbcs    x3, x3, x15
        ldr     q26, [x29, #5792]
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x7, x7, x19
        bit     v22.16b, v26.16b, v28.16b
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        ldr     q27, [x29, #5808]
        sbc     x8, x8, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        bit     v23.16b, v27.16b, v28.16b
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        ldr     q26, [x29, #5824]
        orr     x12, x12, x8, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        bit     v24.16b, v26.16b, v28.16b
        adcs    x2, x2, x12
        adc     x15, x8, xzr
        sub     x8, x12, x8
        ldr     q27, [x29, #5840]
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        bit     v25.16b, v27.16b, v28.16b
        sbcs    x8, x14, x8
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        cmhi    v28.2d, v30.2d, v29.2d
        mov     x12, #0xffffffff
        mov     x13, #1
        add     v29.2d, v29.2d, v31.2d
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x8, x13
        ldr     q26, [x29, #5856]
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        bit     v20.16b, v26.16b, v28.16b
        adds    x1, x6, x1
        adcs    x10, x9, x10
        adcs    x8, x3, x8
        ldr     q27, [x29, #5872]
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        bit     v21.16b, v27.16b, v28.16b
        adc     x17, x7, xzr
        adds    x6, x6, x14
        adcs    x9, x9, x12
        ldr     q26, [x29, #5888]
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        bit     v22.16b, v26.16b, v28.16b
        adcs    x5, x5, x16
        adcs    x7, x7, xzr
        csel    x1, x6, x1, cs
        ldr     q27, [x29, #5904]
        csel    x6, x9, x10, cs
        csel    x3, x3, x8, cs
        csel    x2, x4, x2, cs
        bit     v23.16b, v27.16b, v28.16b
        csel    x4, x5, x11, cs
        csel    x5, x7, x17, cs
        ldr     q26, [x29, #5920]
        stp     x1, x6, [sp, #256]
        stp     x3, x2, [sp, #272]
        stp     x4, x5, [sp, #288]
        bit     v24.16b, v26.16b, v28.16b
        ldp     x5, x6, [sp, #256]
        ldp     x4, x3, [sp, #208]
        ldr     q27, [x29, #5936]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #272]
        bit     v25.16b, v27.16b, v28.16b
        ldp     x4, x3, [sp, #224]
        sbcs    x7, x7, x4
        cmhi    v28.2d, v30.2d, v29.2d
        sbcs    x8, x8, x3
        ldp     x9, x10, [sp, #288]
        ldp     x4, x3, [sp, #240]
        add     v29.2d, v29.2d, v31.2d
        sbcs    x9, x9, x4
        sbcs    x10, x10, x3
        ldr     q26, [x29, #5952]
        csetm   x3, lo
        mov     x4, #4294967295
        and     x4, x4, x3
        bit     v20.16b, v26.16b, v28.16b
        adds    x5, x5, x4
        eor     x4, x4, x3
        ldr     q27, [x29, #5968]
        adcs    x6, x6, x4
        mov     x4, #-2
        and     x4, x4, x3
        bit     v21.16b, v27.16b, v28.16b
        adcs    x7, x7, x4
        adcs    x8, x8, x3
        adcs    x9, x9, x3
        ldr     q26, [x29, #5984]
        adc     x10, x10, x3
        stp     x5, x6, [sp, #256]
        bit     v22.16b, v26.16b, v28.16b
        stp     x7, x8, [sp, #272]
        stp     x9, x10, [sp, #288]
        ldp     x24, x1, [x27, #96]
        ldr     q27, [x29, #6000]
        ldp     x2, x3, [x27, #112]
        ldp     x4, x5, [x27, #128]
        bit     v23.16b, v27.16b, v28.16b
        orr     x6, x24, x1
        orr     x7, x2, x3
        orr     x8, x4, x5
        ldr     q26, [x29, #6016]
        orr     x6, x6, x7
        orr     x6, x6, x8
        bit     v24.16b, v26.16b, v28.16b
        cmp     x6, xzr
        ldp     x24, x1, [sp, #64]
        ldp     x19, x20, [x28]
        ldr     q27, [x29, #6032]
        csel    x24, x24, x19, ne
        csel    x1, x1, x20, ne
        bit     v25.16b, v27.16b, v28.16b
        ldp     x2, x3, [sp, #80]
        ldp     x19, x20, [x28, #16]
        csel    x2, x2, x19, ne
        cmhi    v28.2d, v30.2d, v29.2d
        csel    x3, x3, x20, ne
        ldp     x4, x5, [sp, #96]
        add     v29.2d, v29.2d, v31.2d
        ldp     x19, x20, [x28, #32]
        csel    x4, x4, x19, ne
        csel    x5, x5, x20, ne
        ldr     q26, [x29, #6048]
        ldp     x6, x7, [sp, #256]
        ldp     x19, x20, [x28, #48]
        csel    x6, x6, x19, ne
        bit     v20.16b, v26.16b, v28.16b
        csel    x7, x7, x20, ne
        ldp     x8, x9, [sp, #272]
        ldr     q27, [x29, #6064]
        ldp     x19, x20, [x28, #64]
        csel    x8, x8, x19, ne
        csel    x9, x9, x20, ne
        bit     v21.16b, v27.16b, v28.16b
        ldp     x10, x11, [sp, #288]
        ldp     x19, x20, [x28, #80]
        ldr     q26, [x29, #6080]
        csel    x10, x10, x19, ne
        csel    x11, x11, x20, ne
        ldp     x12, x13, [sp, #304]
        bit     v22.16b, v26.16b, v28.16b
        mov     x19, #1
        csel    x12, x12, x19, ne
        ldr     q27, [x29, #6096]
        csel    x13, x13, xzr, ne
        ldp     x14, x15, [sp, #320]
        csel    x14, x14, xzr, ne
        bit     v23.16b, v27.16b, v28.16b
        csel    x15, x15, xzr, ne
        ldp     x16, x17, [sp, #336]
        ldr     q26, [x29, #6112]
        csel    x16, x16, xzr, ne
        csel    x17, x17, xzr, ne
        stp     x24, x1, [x0]
        bit     v24.16b, v26.16b, v28.16b
        stp     x2, x3, [x0, #16]
        stp     x4, x5, [x0, #32]
        ldr     q27, [x29, #6128]
        stp     x6, x7, [x0, #48]
        stp     x8, x9, [x0, #64]
        stp     x10, x11, [x0, #80]
        bit     v25.16b, v27.16b, v28.16b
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_p384_jmixadd_scan)

// Local copy of p384_jdouble (the proof uses its theorems)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_p384_jdouble)

Lp384_jscalarmulbase_p384_jdouble:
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_p384_jdouble)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only), in the order of use: the top row
// (block 7, 32 entries), then the rows for blocks 6, 5, ..., 0 (64
// entries each), then -G, each an affine point x then y (6 little-endian
// words each), both in plain (non-Montgomery) form, 46176 bytes in all.
// Entry idx of the row for block m with T teeth (T = 6 for m = 7, else
// T = 7), with b_t the bits of idx, is the point
// 2^(49*m) * (2^(7*(T-1)) + sum_{t=0}^{T-2} (2 * b_t - 1) * 2^(7*t)) * G.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_jscalarmulbase_table), %object
.size S2N_BN_SYMBOL(p384_jscalarmulbase_table), 46176
#elif defined(__APPLE__)
.section __TEXT,__const
#endif

.balign 64
S2N_BN_SYMBOL(p384_jscalarmulbase_table):

// Top row (block 7): 32 entries, offset 0
        .quad   0x58e3e520e3bf1501, 0x74eb8f1a3a8ba583
        .quad   0x37b257a8e014d4c0, 0x7869076748c41d59
        .quad   0xc33e88a81812b7e3, 0x98c6a75614777c2a
        .quad   0xbe37b171691f80fb, 0xaf55025085547e4b
        .quad   0xb28ab6c22f6db602, 0xea458b703d68dada
        .quad   0x5621bfc0b3971666, 0x3ddebdcefa183443
        .quad   0x51cc64b1e82a4aac, 0xc82f7d35ad8010de
        .quad   0x54601baa05ba6a1e, 0x1860eb50cb66494e
        .quad   0x3e132778ccbd1dc3, 0xeaaa36e8f4cb7e74
        .quad   0x500bc6bbdf69e45a, 0x99694607524e1151
        .quad   0xeb176b47c5b15db4, 0xacc62e83cb68b808
        .quad   0x270869f8fc1d7687, 0x4c3b245c5fb7f626
        .quad   0x098d275ab95d8df1, 0xf2715df5bfcc7eb7
        .quad   0x0db5ba6a9cbe1ad6, 0x01b99007b1444338
        .quad   0xbd7a951709d4323e, 0x856e73696ba851b8
        .quad   0x6c730092057eca4d, 0x7120310fc0d5248a
        .quad   0xb39adee796375630, 0xd1252bf4d005f9a3
        .quad   0x92c3e91eced8b30d, 0x91f2afe0c9fd2725
        .quad   0xc5086fc20ddcc9ad, 0x0249b8675939e72e
        .quad   0x76bd96da8e7e4797, 0x2ce43e1f82356f38
        .quad   0xae0e816ce8c548dd, 0x35c40a6a81db7fc0
        .quad   0x37f7fb38db37939c, 0xbbaa148420532503
        .quad   0xeb2e7cc0b2488942, 0x6a825b7d786a9038
        .quad   0xe90d802a75d53b4a, 0x4caab4f8d709df5c
        .quad   0xccf7c329a32460b0, 0x3abc3dbe7401ee0f
        .quad   0x5febbe142fe45b84, 0xe4207b052e266762
        .quad   0x6a17de85e0222218, 0xd9a15f58e82836f3
        .quad   0x3ee1622e433247d7, 0x8a56faf7d833e3d0
        .quad   0x964cef446a5a8499, 0x18f1aa7e187e3cc1
        .quad   0xfce07905bb242904, 0x3422ae3c95372ec2
        .quad   0x4dfd6b6ddd7627d9, 0xde3c805b755399d3
        .quad   0xee107dd4c2c15be3, 0xc906b0beff055ccf
        .quad   0x79d1749b15f43519, 0xd714746a57cf1286
        .quad   0x27f12b701c0fa970, 0x806b028327a44c5f
        .quad   0xfd17e7da30c91528, 0x8d252db50abcd83e
        .quad   0x60e1079e1a58d8b8, 0x2fda3969a9db44f3
        .quad   0x4a87ebe41c964380, 0x9dc8e07e7e6e425a
        .quad   0x9e4c940a6b0af53c, 0xd050825e232092dd
        .quad   0x36f718b9962400ef, 0x4c1ebb5faa6aac1d
        .quad   0xf4fa2665d0239658, 0x805cb932603821d5
        .quad   0x3b42892b0e651ce7, 0x60bcf4c41ca64283
        .quad   0xbd5a2a77c7e23ddb, 0x4fda75637306bdb3
        .quad   0xf93b15553d1125fc, 0x4e4925d0d2fffa2e
        .quad   0x45e5eb1bb165da7a, 0xdf30fbc331d7b09a
        .quad   0x347483991349b43c, 0x0ba126d8850eb95a
        .quad   0xaff29bd5f53bc9a0, 0xafc45719f3e146f1
        .quad   0xc4029016aa907200, 0x4411e4b68d333f3d
        .quad   0x1c9ce794f9172d8c, 0x6e25ea845d9629b7
        .quad   0xaa699196de8c8495, 0x5a48ca186292d94d
        .quad   0xae680f14b35da0f3, 0x26da323994e521dc
        .quad   0xf550e3bcc1ca9395, 0x2b54f807ede22e7a
        .quad   0xc01df9a559b1b6fd, 0x3d58209a0a92c341
        .quad   0x7b68307d321ce7bf, 0x373fd3b641260e87
        .quad   0x1cd21c954978a78a, 0x7952bd2429cd8636
        .quad   0xd2b62da8146de54d, 0x2420bd7dd78c2bd3
        .quad   0x4318f6932df48d27, 0xc2a7026fdb7e650e
        .quad   0x5a602c74eb569053, 0x39e933d91a53d000
        .quad   0x78ffccc81e425825, 0x9c650195e13310dd
        .quad   0x134713cd8ad8c397, 0x3174950a46944b5f
        .quad   0x2348ef861b2ad56b, 0xb61f44f5a5685d6d
        .quad   0x396df0b9125edaa2, 0xfe968d9812f525a0
        .quad   0x3284cdb5ecc43fa7, 0x4fc373700836a4c6
        .quad   0xe370e5940bc3d8fb, 0xc5f2dc92b3360e5d
        .quad   0xa804609d08e28920, 0x9325b224e6977f22
        .quad   0x1637ff8df2dc6a27, 0x0f6551e6eee7db71
        .quad   0x9daf8aa6505c06d4, 0x5feada38ef68cd64
        .quad   0xb1401d8584a9480e, 0x30bac26481fa145a
        .quad   0xf98cd8bebc36b68e, 0xdc75ca66ced1c34c
        .quad   0x334de018698d1f21, 0x762b8230f3d8bb3f
        .quad   0x835f05c27a3d10d9, 0x0a2a3a9aa188fd2e
        .quad   0x77ca6b4b5cf84b32, 0x54b89f3315858d61
        .quad   0x2cb81088fd027a27, 0x0e2ab7a1a16a5b7e
        .quad   0x262e3788e849bed8, 0x76f3d17a1afd57cf
        .quad   0x365294819ca5aec4, 0xdface4f44b57df22
        .quad   0xbe3d26e3cdc2555b, 0x81feb9b6ec37f6ee
        .quad   0xa065703d97d203be, 0xcae9f6ed95d1323e
        .quad   0x15dbdfd8898332b4, 0xf2840f1e4eb5450f
        .quad   0xede1842490a622d7, 0x252efc4596a2d5e6
        .quad   0xecfe87a3060da22e, 0x722dedb1301b4d27
        .quad   0x00e2b9076a37d227, 0x75ffb9a9c90294f8
        .quad   0x074ca6b77e31b4ca, 0x0b9201b9d07a494f
        .quad   0x36030560ff413e79, 0x26297077399ef7ea
        .quad   0xd1cc7cec6b6ea1d1, 0x495738c08abc671e
        .quad   0x2a4b01464ffeffed, 0xd67c0a6a7bd0b63c
        .quad   0x13f8553b5ab70ac7, 0x00d24494e8503bd7
        .quad   0x2339b163856bc044, 0x6db3fcba17cd2275
        .quad   0xa3fddadb419ecec8, 0xa9e04c7a7e663e8a
        .quad   0x46928f85085cb49d, 0x7a35c427a58e9c23
        .quad   0xc4474d88f083e719, 0xd2e730835b449057
        .quad   0xde483ecc24209e79, 0x086cd88646bd13ad
        .quad   0xd564699a2fd133a7, 0x1bf78fe9793ebe15
        .quad   0x16f9795d2db043ad, 0x7cc320b36723f4ff
        .quad   0xf501ffe032518458, 0x3b4b01046352d700
        .quad   0xaaf02fb9d93e5da5, 0x5e949473466b3784
        .quad   0x9bf0ca9ae63a7377, 0x5c3ed91988d847a7
        .quad   0xaeb690b1bdcc765c, 0x759b32d143a1dc4a
        .quad   0x73ea2ca69f5495d5, 0xc8fe128aadd3d9f9
        .quad   0x9675bcc6e2d7f92b, 0xb30f2a007f75af80
        .quad   0x1c95f896ec18e51c, 0xb6c89a0e73d6297d
        .quad   0xf4a82fe81094a3d4, 0x128c797f612d6c53
        .quad   0xcea6ee7c9b7bfa34, 0xa5b84d6053af1574
        .quad   0xb910294834307406, 0xe95eaeef4e129ca9
        .quad   0x613a4a81863626ac, 0x91aaaa1f0e8416cd
        .quad   0xb3b4170502e1e924, 0xd04096e5009bfb79
        .quad   0xe121be5ec8ceb65b, 0x6f88f827776313be
        .quad   0x59241fa89baaeba3, 0x4bb89eb7c2aeb8de
        .quad   0x1be9d73208deeb9e, 0xfe96c37064f851ec
        .quad   0x0057af4f5b744f0e, 0x56416a2295846f20
        .quad   0x8fc105e549fbee14, 0x1493383b2d4a1e5e
        .quad   0xc2b75a4910be3aa6, 0x42b13312a3395cf9
        .quad   0x459d09df7d9aa22e, 0xf09f3e626e5318df
        .quad   0x6314a307d00b8cd6, 0x591270100782943b
        .quad   0x85dd6138e318947e, 0xeef7f0217f607f17
        .quad   0x0e93f848e5ae3737, 0x9141b331d6c8fd7c
        .quad   0x12a9906db6db3264, 0x8ea4853a6a826c17
        .quad   0x0c6a6b7730d82d07, 0xd230592e95ded7d4
        .quad   0x7b3a2fe5d36b546c, 0xdb3f0563bcb1a082
        .quad   0x14270ebfefe0a8c7, 0xe94e5f70acf5b6ec
        .quad   0x9817021c7c510033, 0x31ad63ac3f87bbbb
        .quad   0xddda071b7d427327, 0xf9e3451716e4772d
        .quad   0x2c043e4651ce2640, 0x00e6ae9419a21fed
        .quad   0xfcb6de75608e870b, 0x9c751951b6115fde
        .quad   0xfb8c3d0d8b704efb, 0x8152a967984bc0d0
        .quad   0xd4cc6f44b58fc43c, 0x2e0242b06f5a51d2
        .quad   0xe0c91199a02ed067, 0x0955a6de47664e0b
        .quad   0x1455bf28f54cc05d, 0xfb57907370c4424f
        .quad   0x6d8c2cfb777bbda1, 0x76bfa7c78323316b
        .quad   0x02a1848d13596947, 0x13213ac0169bcf7d
        .quad   0x7f49ac6daa711d61, 0xf21c17ed737a6a1a
        .quad   0x9057a6f718136fda, 0x9981f7b9dea99403
        .quad   0x3e1baf29c8c30657, 0x521de2f1b99e2b99
        .quad   0x3e66be11c6c31f77, 0x2ae1f0e36d63340f
        .quad   0x79cf7a4519030cf9, 0xb250515d50a38eb3
        .quad   0x1ecd3b1211cb648d, 0x2854237a2bef21cb
        .quad   0x45c29947d7d131ce, 0x470b3b5d027274cf
        .quad   0xb202f9f23a7bf4c4, 0xea595ffb588ad1d0
        .quad   0xd93cd56f0dde43ed, 0xed1f83d03e527cab
        .quad   0xeb593e2c9cda1131, 0x2fd9fdc7fb259da7
        .quad   0x64bf66e13d5a06b8, 0xa9c1959e798fe0d0
        .quad   0xa70f521a1a188c5a, 0xe45ab160ee20d337
        .quad   0xc1c6eb3e010ee195, 0xd6bc680b5c9d4678
        .quad   0xd9076be188df03c7, 0xbb656710180bb49b
        .quad   0xd6c4111782a1824e, 0x67278f49e2aec132
        .quad   0x6c201df53a27ba32, 0xb960c3c64ae769cc
        .quad   0xe83a6389c414d725, 0x82d45225895d8d31
        .quad   0xa3ede07334d9d2e0, 0xd7ba62034195440a
        .quad   0xae9c98d1263501d6, 0x75f58f48cd4987b8
        .quad   0x10a279620fee7dec, 0x5c232133295f0996
        .quad   0x682f91a6dbf1dede, 0x222a0ca24094d0be
        .quad   0xc5af5b911ccd0bc5, 0x007e7df53837218e
        .quad   0x0e5663e407d731f7, 0xe28dc25854632bd6
        .quad   0x0f8e77602e488cdf, 0x7559e5e397c2974a
        .quad   0x34d6e26b1d8527c4, 0x42a15315f2ca4a40
        .quad   0x905a61cb9bdaeb31, 0x44dccbfc6a7ec3fb
        .quad   0xb88f013446c96418, 0x2c25f524e70cb995
        .quad   0xacdcc2fc19e9ebf1, 0x1abcf103505f33c8
        .quad   0x7e1d2bbe928e458a, 0xa1e1f4c9d1a2f8b0
        .quad   0xe560a8c539fcecc6, 0x9250214570b05f18
        .quad   0x61663eadea284fd3, 0xbba9d7db611856bb
        .quad   0xa4435a02696822c0, 0x4ed108b070705760
        .quad   0xc82c78aba9ff41ce, 0x6c63fdf48e6b8017
        .quad   0xdd52372d2949ac12, 0x88c78bc4b5a0dc55
        .quad   0x908ae1939d807343, 0x9058dd1c7877e363
        .quad   0x35f945e205498ae5, 0x1741cb8f37bffc60
        .quad   0x43746b8f608041ab, 0x604fdd59840eaeae
        .quad   0x70f0878bbd1b24ee, 0x92f718a1a958ae72
        .quad   0xb0b8c0bd2d7d8d04, 0xfe21c2dce5835654
        .quad   0x175fc425df877dda, 0x58644ce202526276
        .quad   0xda7aea89ecb906ad, 0xf6c802772b75e4b2
        .quad   0x056bca74899c3c76, 0x89479a485f5a8724
        .quad   0x4cf5e749df72d276, 0x90bef3f026a1dbe8
        .quad   0xb11f6e3fc9eb7105, 0x72da636b04330edf
        .quad   0x33f92d8e18fc7377, 0x533cd10f8b465315
        .quad   0x9625146ecb580f6d, 0x54bc0bdb6483b57d
        .quad   0x7d5309409ac4a0b5, 0x0154439b7c25153e
        .quad   0x528d7973f4b35187, 0x032fa73168e82905
        .quad   0x17af6077f74748d9, 0xb5b0cb33071754e3
        .quad   0x2e3df583c71bbe72, 0x15ce476536f4bae3
        .quad   0x3a4f074357b9136e, 0x37f3306c76189722
        .quad   0x39d4a9e8141ba8e6, 0x24057e9f81f933a3
        .quad   0x4a040e19dc7005b7, 0x9e5fedf328840163
        .quad   0x84a4225363c84070, 0xfeece80c61c7aef4
        .quad   0x5511552942f05b7a, 0x65c7eb55ff103fd3
        .quad   0x3b4f2bb609a8d9ad, 0xf4376b5ad4e17bfd
        .quad   0xebfaa3d7c5452b4f, 0x66aab301bd627477
        .quad   0x7c92378f31fb3862, 0xf27dda86a3d0207a
        .quad   0x6f49288e2483f11a, 0xf57f38a94bbc9e3d
        .quad   0x6d26ed3961eeca8b, 0x4b130954227ecab9
        .quad   0xca8bda988c549166, 0x1a933e55cc741900
        .quad   0x8178eaaa1d28ec80, 0x762a89f6ef10e867
        .quad   0x6fadc427bfdcdd95, 0x8f6505696df5230e
        .quad   0x0cf74ad8b956f944, 0x9e35f3c374483b0c

// Row for block 6: 64 entries, offset 3072
        .quad   0xc65f5d3a873d4cda, 0xc5e988ae7d8aedc2
        .quad   0x2e5998fa6faf8f19, 0x4dfc0402216423f8
        .quad   0xd422523c2cf7ad9b, 0xe84d8dcc74c388af
        .quad   0x232554d069b3d4d4, 0xf47a6e8738faddc3
        .quad   0x43c99adb680d2de0, 0x1a698ca5d9459662
        .quad   0x021618c96d4a65c4, 0x2cce7ce5528ad863
        .quad   0xb0ed68783ff656ee, 0x20ce4f8cfa2daae7
        .quad   0xb6b18000ee7a1814, 0x656d252f900b664f
        .quad   0xd3689f4f5cd226bf, 0xf1743b0f5e6b37ab
        .quad   0x9a15abb4b6fff1b3, 0x1c6e34d7c3c00aae
        .quad   0x1cbd9b79e32bea01, 0x965e6868255f85e9
        .quad   0xb9759ab0b2eb2d7d, 0xbdf6fa96f31acd8f
        .quad   0xb89f5003fc243edf, 0xd4e6f45d541b5a35
        .quad   0x921907ca5aad961a, 0x6633a0cef746d241
        .quad   0x56a9fceb09a695f6, 0xf71e7d17c401da25
        .quad   0xf733e303fc5e2c2c, 0xf45438707df333f4
        .quad   0x978c0d4a40691640, 0xcf75c7757e968bf5
        .quad   0x17cd75d1799df38f, 0x432edef3a838ff2a
        .quad   0x679e86cc02724008, 0xe19ca344090a438e
        .quad   0xfd905780df6955c5, 0x13732ff52f3b56ff
        .quad   0x3355f3846fba02fe, 0x37d65c142baca259
        .quad   0x7590caa4638d44b3, 0x276b8a7c5936a228
        .quad   0x261dcd323e59ac53, 0xc060c2b165fbbba1
        .quad   0x744829be009dd50b, 0x5f63080d28d1b995
        .quad   0x4fddaeaa5f824ab4, 0x9f883d23aaba4c00
        .quad   0x4ae5bfccbdc872d9, 0x2b16ebcc05fd3ccd
        .quad   0x5bd0e85555aa9d90, 0x198596d5f3c9bdd4
        .quad   0x5229183a9fe3ada1, 0x8f66307561d2126a
        .quad   0x6afbc86fc4d2bbe8, 0x81741f49f8309d60
        .quad   0x6595a48ccb531cb9, 0x1e550b62e5cabd59
        .quad   0x1b2f45b5b622a5db, 0x7c685792a288720d
        .quad   0xf5c82e2ecd925d5c, 0xd22e69c16b3de526
        .quad   0x5e14373925f22c83, 0xee1193b447ce6128
        .quad   0xeb4de84960cc9de3, 0x5fd2c84c58be88fa
        .quad   0xd30a2f7e84893335, 0xaa09823ef4fff1ef
        .quad   0x574a39f71f503c0a, 0x0149ff5e54873b40
        .quad   0x555d2b6d402c47af, 0x7adb2548180c50a2
        .quad   0x486a0d3c7657e440, 0x1fea73f62fb340e2
        .quad   0x93cb303516733d54, 0x198715fc9f457fe1
        .quad   0xdbd090352dab04cd, 0xefcb5919bdff0d93
        .quad   0xb7b1cfd770e02e7a, 0x355568edc3dc286a
        .quad   0xa9791bd13ad24f42, 0xad8644705c208cec
        .quad   0x9f871c010b5bb11c, 0x099080b7d1626cf9
        .quad   0xfe82e2e4e9dacf54, 0x4dd342c3e021fd78
        .quad   0x6e48a64ae868dcf8, 0x010e3a770f11c14a
        .quad   0xd43770ab04f866b9, 0x26cc95b53a188f6b
        .quad   0x676d4c9033abfc00, 0x72a1ca3e069591d5
        .quad   0x83d6a8c700289254, 0x2d0cb4999284038e
        .quad   0x5d70ca1e9aea5cce, 0x266155eab54edc34
        .quad   0x4cef541613cccf4a, 0x7fb3166537fdaccd
        .quad   0xaf130fc6d004ebdd, 0xee4fb74fd98a0657
        .quad   0x626c201b8550f7cc, 0x31571536de282174
        .quad   0x872a791ac20add60, 0x903e9a706bfb3275
        .quad   0x673af794a6a305e5, 0x72dd773057760ac6
        .quad   0x759152ab8b38488b, 0x5bfacab8fee05084
        .quad   0x0d896977e2c898a4, 0xfbeffbe39c48c98a
        .quad   0x1817db40738595c1, 0xcd56b5419839a49c
        .quad   0xdaabc54b18754b84, 0x2167b3c777d28046
        .quad   0xc4da56f5cacad0d5, 0xe699cf1bbd1b3788
        .quad   0x2e8d2ec356897eb7, 0xea09dd2176773aca
        .quad   0xc0f543602d9808ff, 0xbbcc859cf04cff1f
        .quad   0x4dbb6db169a0ecc4, 0x3a14f6fe4da5c41a
        .quad   0x811a9214671c1251, 0x223f353909fd351a
        .quad   0x4b48fb4e1acecabd, 0x80988057bc47d957
        .quad   0xc6cd410b4ab618fa, 0x81f84c70cfcc6a7a
        .quad   0x2b52b7e60103c3c8, 0x6d6eb5dc5ace04ed
        .quad   0xf15b2f9a0bd2bc63, 0xd122834ca7afe4a4
        .quad   0xf35d85580bd6c952, 0x05cc9621cd5143ab
        .quad   0xec78b4cabf2f74ce, 0x4a6c792cbd65c6d9
        .quad   0x4c36a7732507ad57, 0x30e736df9c0f48df
        .quad   0x814b58c928058ab2, 0x72bb9228029b9faa
        .quad   0x0276f704a5fa45ed, 0x41c49e1206f5adc6
        .quad   0x8f923d07893dd762, 0x6197b1c3714c2338
        .quad   0x0a21b82ddbc959f5, 0xf258253fbebd77e9
        .quad   0xf4821eea24c68545, 0xc40ef0692f546324
        .quad   0x9f8c5e41db01049a, 0x7d11f174c2e47f60
        .quad   0xf5b4df0e458ddc7c, 0x9e8df1bb6e9f73c6
        .quad   0x23d94f4cdcc7a525, 0x45768b548cd03e1f
        .quad   0x2950c8553e088bdd, 0x6b7a524ba5f2acea
        .quad   0x4d7bc2f0ce2661bf, 0x55d3be97a22f18e3
        .quad   0xc0c8e16d1d30de34, 0x900af1c52b598e95
        .quad   0x0c6f521b09a52a68, 0xb6b803211a18c810
        .quad   0x4f00c5d240445ea0, 0x09b12773768579cf
        .quad   0x9b3c9ad01603c1f5, 0xbf0095e29c722403
        .quad   0x93c1e64ade017591, 0xca4675e2f3ea60f5
        .quad   0x6b600e8e63d9bcb5, 0xc23941bbceadac6e
        .quad   0xdad16fd4077089cc, 0xaca0d0caa7c41ca9
        .quad   0xd550637326a4a2c7, 0xea73ca24fb64c7e5
        .quad   0x2e1c4e1ad1089b49, 0x5b15544dca374423
        .quad   0xf025c668010a7912, 0x25357383c173edc5
        .quad   0xb0f8d868fc5efc04, 0x0e5f3292299c7202
        .quad   0xa381fa2c7e6806b3, 0x4c86a7fcf61b9bc9
        .quad   0x0686db525a21ecc8, 0x5c0d0063c4a15baa
        .quad   0x2944f216570c0147, 0x23b219f04c933032
        .quad   0x33db61a9ba4303a8, 0xc3164a69041130a7
        .quad   0x639c75bee85f79af, 0xc5aecdfd6edd12d4
        .quad   0x6639595dd3c54116, 0x42ec65c285c58149
        .quad   0xcbdf90bb5a82debf, 0x3cbb9973720e9832
        .quad   0x6be62e7f43bbe91d, 0x8b717b72f1004b03
        .quad   0x3c6a352d96adc8a3, 0x473c8ee3cd12231f
        .quad   0xe5f540857ecee21c, 0xc0f7078a8dfd23fc
        .quad   0x3b5b513064bd41af, 0x5c60ed4efe001ac2
        .quad   0xb28737086a4e3dc9, 0x5139e1a59d1e1142
        .quad   0x6ab04a9c558bbbce, 0xd4e6df909e16c598
        .quad   0xbc02f95496239e83, 0xc3b7bf0b7f375072
        .quad   0x9101aee9c441f324, 0xa863ec4b0cde70e0
        .quad   0xef5c3759d9ed0e0a, 0x25a526694dfe98c3
        .quad   0x52dc07d07f8a8d3c, 0x909e7abd579c4e52
        .quad   0x67039a44cc9f5032, 0xec2e1bcf7f02ba83
        .quad   0xc232222fff2d82e2, 0xe658aacdb9ddc48b
        .quad   0xd5bd2aa2a57ae03f, 0xe132264fbd9c1013
        .quad   0x9a6b923d89e851af, 0xd4ffd2dfc59ed9bd
        .quad   0x2f4f83d3ff36bcf2, 0x78abaa88d8ca5376
        .quad   0x94453323dc28aba3, 0x7b22a8467faeeae7
        .quad   0xd14b6de71129114f, 0xa37a0b84e77d46c1
        .quad   0x26e141a03b2ba95d, 0x3c5d5d96671c814f
        .quad   0x7338f6035a0259b4, 0x41adff9e99dc3f84
        .quad   0xdcac028546cf8f6a, 0xe630bc9c97d9b5b2
        .quad   0xecd8914bf6a6f20e, 0xf34222c98999f6fb
        .quad   0x347acd79aad6dd8b, 0x58ea0220d57bdf95
        .quad   0xde2e865347db36ce, 0xb892d12962f2891d
        .quad   0x653f83e725e15abe, 0x0cf1575951f9a55c
        .quad   0x30662952dadf9e28, 0x5eda5ee8eb95c4a3
        .quad   0x398fe4f2a08f9851, 0x7d0f0bfb4eae754b
        .quad   0xc8995b8f898d5cd1, 0xb180cd9ce55ea7f2
        .quad   0x86361ea2bccf62b0, 0x632fbd0e25ee85c9
        .quad   0xe6b537469f880c95, 0x21154ab75c90d32d
        .quad   0x8c06aa6a67d93ed2, 0x071c9ecfa7d0e341
        .quad   0xb6bb866ca7774111, 0xa5a374564956909a
        .quad   0xb5d82914776ad4ce, 0xeee08dc7267ae953
        .quad   0x4a1a03f35dc3a535, 0xf2a057e3df1e8f72
        .quad   0xf52245e9f5a92734, 0x040fdc863a0d8f36
        .quad   0x27f023819c16aa3b, 0xad3a05fd41aed1a2
        .quad   0x5ba27c0bf6fe7e1d, 0xb0dfd2c937542dbe
        .quad   0xb3d80905e6946de9, 0x0d6f47e86cc85865
        .quad   0x5389c8a4cd2b7f97, 0x69337b24ec6672ef
        .quad   0x3de588cc5d834aa7, 0x53b1a4e11f632378
        .quad   0xf4502f25efe580f3, 0xa52b2fb0dc140b98
        .quad   0xd40c95ea3b2e973f, 0x643ff1ce4ad7ffea
        .quad   0x36a7a6ad6f6b3cf6, 0x2c959dc1814783b5
        .quad   0xf41ddadcaae76306, 0x92c8cb191464cbb0
        .quad   0xac88af757e01b364, 0x8d572beb82c55437
        .quad   0x70f0c5e4fb6671a7, 0xd82cbaadfbd5a4c2
        .quad   0x18e7909218242c0a, 0x170dbb233bd04a0a
        .quad   0xc97302decd283173, 0x1ab2b542b2b91347
        .quad   0xd263a0f3efdc4ac3, 0xd61e3fcfca7f6ab2
        .quad   0xdda91b357afc8f78, 0x55dc62c2835d56bd
        .quad   0x2435d122c6195244, 0xfcb0da7b70147db1
        .quad   0x80644f492d699a16, 0x8f161c575a791e54
        .quad   0x1fbd6867f4c3cdaa, 0x8a0debace8131de2
        .quad   0xdf5f0e10c4e02b33, 0x2f1cc2ea4eb7cb77
        .quad   0xd05d98e15686cac1, 0x445283c16cf5be9c
        .quad   0x7cb167b74ba35e62, 0x487c41e2a4bf5ab1
        .quad   0x128b02e6f93dd0a9, 0x5142f96544178ba2
        .quad   0xa31e68b49dddbf1a, 0x416b98427ec1fd2b
        .quad   0xb42199db4f6c21dd, 0xe37ef24e62305738
        .quad   0xbf37ad84da77fa38, 0x9a9a52a9b18404f4
        .quad   0x74358d9c24580c14, 0xe0d552a19a5711f1
        .quad   0x244fe5f369e5485a, 0x9d70b1129a37e3fc
        .quad   0x6b34edc66cd9d9ee, 0x7b2868ecac7e4744
        .quad   0x8ec6d3b4abe00be3, 0x7189f73199904d8a
        .quad   0x5067ae1ab6167a9a, 0xc56d16eda8190ebd
        .quad   0xbd8e8b86460fd86b, 0xbfd09ce8abe0824a
        .quad   0xa8a699d66a76cc5d, 0x8a08cba2845c2b8f
        .quad   0x994388f7780ca572, 0xd179be1a2e2eacc9
        .quad   0x2fa2f9e439708853, 0xb0bbd2d14165755a
        .quad   0x08c525af2b8d722f, 0x68efeccb7eee8b65
        .quad   0xfdf7a464c2cc2c26, 0xc90b2064e58f3868
        .quad   0xe1e1401c3a76cc23, 0x71f190985acb7368
        .quad   0xf057e0f7837e36fc, 0x352dc81bd0b3ef77
        .quad   0x3dde19a014c151db, 0x49e5beee5a0e4329
        .quad   0x9ad11a0c903420b7, 0x80a76f1e508f0070
        .quad   0x28dd6da07e1fced3, 0xd6ee88e49d6bfd06
        .quad   0x3783e9129c7cd9da, 0x481511bdd89514e0
        .quad   0xe883ef308d54e874, 0xd233374112d77593
        .quad   0x54eb128901701700, 0xc23d8532ae8ef406
        .quad   0x5ed2ec479e7fbb3a, 0xc86cf6a2e2593d5f
        .quad   0xdf894b59a74105e9, 0x62a3e0f188a7f434
        .quad   0xb9c16955ad7852d1, 0xc9ebd0fbe531360e
        .quad   0x37c020ddf9451011, 0xde60b6ee6240067d
        .quad   0xc785b8b2700d45cb, 0x753f135e8a44e107
        .quad   0x5f4fca269f9e7270, 0x4f9e6d47428757bb
        .quad   0x0a47950e5972e3ff, 0xbdfe728ca4bb8d1e
        .quad   0x21c8542c7d632303, 0x1c2a570a1d0d9814
        .quad   0x227d33811c1904d1, 0x52d47aca97440762
        .quad   0x54facbe23edfe9c6, 0x33285525419a09a9
        .quad   0x50a03a57eca7d02c, 0x8cf28d6d1194ebb3
        .quad   0x8306c18715729c79, 0x73a2c1be0a59ad34
        .quad   0xd3cc08f6e649aa9d, 0x29595527add27271
        .quad   0x7776cd921f66adcc, 0xe0b29aa7d6be0e08
        .quad   0x3275bb564bbddba8, 0x91431d6f3e2da081
        .quad   0x8ec70181a33deb27, 0x75a7454c826d20c0
        .quad   0x2fa1e44f7369532c, 0x31cddb9a3ec893f5
        .quad   0x79e9ded3566ef9f5, 0x04d1de9a5a4b0e44
        .quad   0x2a4eb29bb519ea45, 0xba923c2a5481a602
        .quad   0x0b2165bedbd2ed08, 0x543f6b6bc3a75721
        .quad   0x6886a4c5f96f5909, 0xe1a1fa51deac5efe
        .quad   0xfdb2bb978805b53a, 0x2ec57501699e96c7
        .quad   0x573d08d148194b02, 0xea8c47631126946f
        .quad   0x302de20d6f624183, 0x7f28ba12457be9bd
        .quad   0x4d402bf31f17bd45, 0x2892a1b3e2364a91
        .quad   0xf33034fd4a9fc070, 0x17aefaa23b282f25
        .quad   0xe7881858cd487eee, 0x1ed9b3cf204af9de
        .quad   0x37c4c96efd44a415, 0xd68140b596376ad4
        .quad   0x11e12a1352214dd5, 0x1307cfb1433f544b
        .quad   0xc98e2aade432a345, 0x0be6fde1529646d7
        .quad   0x6723a5eaccc02ab9, 0x6f1cb164083011b4
        .quad   0x0fc03d6a8125f2ac, 0xce2835789e701a25
        .quad   0xd282d6fa6437e42d, 0xda79fec055b39f15
        .quad   0xc23c812524dd361d, 0x6d3db8f5a8c5a612
        .quad   0x1e9eddf2af0093d1, 0x3d007d2a88957d8e
        .quad   0xd5994f263c287363, 0x467c93d99ed81676
        .quad   0x0a84bc98b9c5d206, 0xafa04ab5af8c27bd
        .quad   0xb63a28753024d35d, 0x76c74bde357faca9
        .quad   0xe70751458a6077a0, 0xe28c2baf8629007f
        .quad   0x24ab4fb6a40b1af3, 0xab4b3b7f0798d98c
        .quad   0x8c5ab1e95d868861, 0xb55ab94bc3b2d7a7
        .quad   0x9f46a87a8d9e980e, 0x45bc8205eaecc042
        .quad   0x5e498a1068f4d5d9, 0xb4145511e16ffc56
        .quad   0x56bc69f5d178a7dc, 0xf3aae75109ed78be
        .quad   0x92d13a10b1cd3a9f, 0xa72a6193595efeeb
        .quad   0x96aa91636dd07363, 0x8bcf49671262238a
        .quad   0xb4713e2a46665946, 0xc0205b94e3f44b69
        .quad   0x7e5ea3a03b1fca1a, 0x010490094d165616
        .quad   0x62d5f46b06bf6d5e, 0xe4402cf690538929
        .quad   0x9596d1f4f337a1a2, 0xce1b25618d4ec0da
        .quad   0x7c9c8c86ce6c7410, 0x20376422bb35cc19
        .quad   0xe1243c9d53be5586, 0xa5674300d8f5ed79
        .quad   0x63e3a98ce6c54daa, 0xcc9a73afc1509e31
        .quad   0x5152b88f54237b2f, 0x8110ef5dd259def0
        .quad   0x4243fd2f303c382e, 0x4276746c8e64fe8f
        .quad   0xb4c9a550a32967e0, 0x3651e273cfcce462
        .quad   0x589d34446c62fa8a, 0x247afac00f868dc8
        .quad   0x9984835cc37bf9a2, 0x6bc050a12f69a4a2
        .quad   0xff2977733d6976b1, 0x6ac923d2f5df0f3d
        .quad   0xafb045c27eb164e5, 0x344df70a48a39f83
        .quad   0xaf753afc000cd776, 0xd984dbdf47112fc5
        .quad   0x9023c2dff66d586e, 0x152565c211ab2f7c
        .quad   0xa1a75e0d45e849be, 0xb829ca56270d4d94
        .quad   0x48656d6605647f59, 0xbea17d7c6147168a
        .quad   0xc48aa4bc2efd3e2b, 0x349183341a9af507
        .quad   0x40dbd841b7a099fe, 0x454e24809ecb80ed
        .quad   0xcb0c540bac45bf7f, 0x9f84b188de73d9b6
        .quad   0x17e768e1317243ae, 0x623d6b359d3b44f3
        .quad   0x2f2eed11019ce8ef, 0x201639fe67ece09a
        .quad   0x2bed1418632cfbd3, 0x03430867a0007a09
        .quad   0x396b4c31acd58c3b, 0x38383e6f24278861
        .quad   0x3cea42501b031d60, 0x8e9e8f7a173275a7
        .quad   0x4700555611cc3016, 0x042e41850e80ccf5
        .quad   0x160ab0c3eab6046e, 0xeca307ea6771f551
        .quad   0x72e25de76644556b, 0x72f6fd74a08fffb7
        .quad   0xf4debf24647d9103, 0xf6d104e314d66be9
        .quad   0xd0d7f555fe612d9e, 0x33f0f7166e45a59e
        .quad   0xfe7382f8710f1de7, 0xa12a4f215df2d585
        .quad   0xf9a5821e1f125fb3, 0x97ddbba67fd51146
        .quad   0xdf7b1df478fc6d66, 0x44283157dacb5bf9
        .quad   0xbae9c3d4bfbd522b, 0x8e01b82caad6357b
        .quad   0xb3c7f303e21f6a14, 0x0587e10a1a03a166
        .quad   0x6a4585ca79880fac, 0x5056f437dbb85d9a
        .quad   0xad47f4e4e8d5fb5b, 0x744ad55d1427f202
        .quad   0xef7d9a8aad0286be, 0xaaa1fe4278e1c16f
        .quad   0xc7f093a801f19137, 0x34e62d520b7c7061
        .quad   0x8200d75d4f5dd491, 0xcc37c9b05ca4733b
        .quad   0x813244824e78dbca, 0x8145f88205ba19e7
        .quad   0x64cf2376071fddcd, 0x7cdbd4254fc36c23
        .quad   0x46d90cede258f392, 0xe5dbe00437013f8a
        .quad   0xc99ea07d3da5fb04, 0xdac9f8eb52520818
        .quad   0xbc2152794849187d, 0xc1e2a48f4e629e78
        .quad   0x806cf836c2bedaae, 0xc42fa0285c0ee88c
        .quad   0xed4971f689a08580, 0xbe8056b5def7ae8b
        .quad   0xf9ca500eb983d7da, 0xfdf3be07f952e7e8
        .quad   0x1a8b3a8eee0ef1e4, 0x6a4385ed692dfe79
        .quad   0x5d3be4c995cccaf2, 0x46dae157734b3188
        .quad   0x445c61dc2a9acc76, 0xbc8a5ea02d1d7d46
        .quad   0x725423cbcc9f13b1, 0x8f27dd94c3552026
        .quad   0xeebfa7218a900e8e, 0x5315a95f714e996a
        .quad   0x217fec3f2c5f50ca, 0xaa56d22004a989ea
        .quad   0x5359a232a4bb010a, 0x17d1d98c02ef607d
        .quad   0x75e99de37ac3f504, 0xef7662a5988710e7
        .quad   0x67073eebd901fba0, 0x51d8399befe89d9c
        .quad   0x67ee0e1a4d2f5d8b, 0x054b8b9a13e58fa7
        .quad   0x20c1564113156e80, 0xe2c097632c35fcbf
        .quad   0x1387c1e2bfa8b178, 0x2d682dd7908c6072
        .quad   0x582a2b72621ffc6f, 0xb56fbbb250459554
        .quad   0x058c09dd7c204358, 0x2cc2d990a9304060
        .quad   0x7b545cd0249325d8, 0x56ba53c232e599a6
        .quad   0xa1ccc23f65282fb1, 0x63290125ec2b575b
        .quad   0x7b1b5d423502bef8, 0x28ec1477a4dfe720
        .quad   0x6161323b1bc616fc, 0xea87b1d678d9fe3f
        .quad   0x7f897352057e7f63, 0x69f1a633dd3c1642
        .quad   0x0bd759405b65d708, 0xdcd8ce87b3e4b9f3
        .quad   0x96af7f6709138b6e, 0x46eb0bb9bf178d53
        .quad   0xa22a30d14e883c0a, 0x909906e02f8390a5
        .quad   0x1fa715f3eb93034d, 0x45717148025cd456
        .quad   0xc6b41da3571cd83c, 0xfe04dabcd48ba16f
        .quad   0xe3ffc9c56d380edf, 0x4c154bf08e071cce
        .quad   0x05d8e8b83e583663, 0xe80353ca79e07020
        .quad   0x507f790b0b3136c8, 0x05f90565691dcf69
        .quad   0xf314fb0cdec61fa1, 0xf1b8aca8ea9b5034
        .quad   0xb1be932d59dcf43c, 0xeef87376d9b39388
        .quad   0x415eb39f9ace2808, 0xfea469f8769bccd8
        .quad   0xb4d03c3a3be9a09a, 0x14955b6f56fb64e2
        .quad   0x1f5e329ced7f2642, 0x76c3d877f0be97ae
        .quad   0xb5d79408fe04d686, 0x1cec570b08697256
        .quad   0x13c393964f521ba2, 0xdba68aad5593a3f2
        .quad   0x70df998b5f79836b, 0x1134e1ea8f53524d
        .quad   0xed83b0419c4c23f2, 0x463efad06397eedc
        .quad   0x27ccc8ccbeffb025, 0x79982df03688671b
        .quad   0xeae9f291d762af58, 0x48b1efcee8f09a33
        .quad   0xcd8c7b42c3c9083c, 0x6f040867c34f78f0
        .quad   0x2b0298aa85675c81, 0x2bc8534d2cffcb2c
        .quad   0x68c4747ff746f2b2, 0x21a01fd287ba264c
        .quad   0x62bde4403d518f54, 0xef9ee216a3ae12ec
        .quad   0x2e24c9c16515caba, 0xbb5e998e31dcd4e9
        .quad   0x1a074f31df651506, 0x6b639e4621942260
        .quad   0xae5e72b62cd08a00, 0x14e28ba8e0b2a35d
        .quad   0x5745292f3270e394, 0x9790e6d74f587330
        .quad   0xda5d170ec94519ca, 0xb8b13c04f8961f98
        .quad   0xc89f0a2f3ceaf671, 0x0e572fc3ff4e9938
        .quad   0x283cb3aeeb05a491, 0x504abc369b481c32
        .quad   0xe69efb185fa2df66, 0xffa6a97f4adb74a3
        .quad   0x15da558027509020, 0xccdf3e68a4dd4c84
        .quad   0xfbe1d3617e9a192c, 0x84f20fff3d368f50
        .quad   0xbd17bd437f31ba53, 0x69e5cf45563a3b71
        .quad   0x67a2d03aac89b1d9, 0xf6eb1a0920554620
        .quad   0xb348997dfab3a92d, 0xb655a817bf69f3db
        .quad   0xaf8d613452c76a92, 0xa5cc29d5c02866ba
        .quad   0x41c477fd4a6bcbbd, 0xd62fbe6e70327ee1
        .quad   0xf3bd163882477e42, 0x33b32fb98989c164
        .quad   0xb426b59c36e2fe45, 0x6187568cb0f4162a
        .quad   0xf77cd2d32bdd1b05, 0x862c4ae4fefbed32
        .quad   0xb1331da76b67e6c5, 0x94031fa0a9577cda
        .quad   0xbc08b53f7a2e1107, 0x0753a75f50a85e91
        .quad   0x41487e63f1735d95, 0x29ad61d55780a9b5
        .quad   0x1b7d3a2c8f8c1431, 0x140d44b5e7986e2a
        .quad   0xbba1b3ba532b3d86, 0x5de4c874e42b278b
        .quad   0x102d4a9abff40e2d, 0xb86d0e4c5dd5d93f
        .quad   0xffd9394f73756c06, 0x0bb5c374e716caf1
        .quad   0x1e5e5a1844c27ed8, 0xc5a99470e2153b04
        .quad   0xb602519802013f60, 0x0346011d2aa6a072
        .quad   0x84eb53a1fb0f4844, 0xbfc09f80c609e0ce
        .quad   0x0f94e02547b89e09, 0xdb658674d23698cd
        .quad   0xde906fc332a74adf, 0xcfc0c30c84d5fbe1
        .quad   0x18dd9b5a87b1fc22, 0x41a29a1bad106fcd
        .quad   0x0f2e554963bf8f45, 0x7b3f8c3eb890fa69
        .quad   0x2bb99fd156c54715, 0xfb91a8bb3f434c72
        .quad   0x0e39f581ee4fda46, 0x2f16086917dd4479
        .quad   0xa545d9e85bac6f23, 0x1a17b0cdc3132da8
        .quad   0x7b982135724c7346, 0x79ff80425a67213b
        .quad   0xd744093046aeaf54, 0xe2961506ac8107ae
        .quad   0x768e185fa4462cfa, 0xa111f2f381b3efa5
        .quad   0xd90e82047c569440, 0x4eb881a441eabf75
        .quad   0x58dfbaccee1f9a5d, 0x926d43e5153722a5
        .quad   0x2fb43749faa3773e, 0x42bcb957e3eafcb7
        .quad   0xa3da70b3da5135ef, 0x704b630957cab8f8
        .quad   0x4b6b7ed424afc04a, 0xe67094d2c2b7f6cf
        .quad   0xee62db6c02506f12, 0x77cc68f3ad4f760c
        .quad   0xba26b15b96a2b75e, 0x0cc7530d9d1aba1b
        .quad   0x49667fc2769d7918, 0x8903ce7c98b2fd65
        .quad   0x679f5ea9d46b1ebc, 0xf775983552ee46c1
        .quad   0xa518e62bf3fce555, 0x20a9c98616a49f32
        .quad   0x03420c4f36ced588, 0xce432c78aa190db5
        .quad   0x82e6438a83a70027, 0xa38c65f99e5fd42d
        .quad   0xd6732d597c278438, 0x28544d403e64bb82
        .quad   0x5415bab926a8771c, 0xc8e9528395b555df
        .quad   0x5bd0e5ea6c9ba61b, 0x2f5747c6c70d6009
        .quad   0xcbdf7ab89f629692, 0xcf46b4daba367596
        .quad   0x064e46ea73e98482, 0x1dde7095e51f850a
        .quad   0xac240d9964016e29, 0xe4b54a8e76e5cf9c
        .quad   0xf1b294987d5dc7c9, 0x5f0d27e35e3f0d96
        .quad   0xbeed7a965c042261, 0x89bd5d81f5d20abb
        .quad   0x9ef83fae0d465f3a, 0xab899fa688ea18f5
        .quad   0x3e55719ae2a7432c, 0x42f9ee83b5b5928f
        .quad   0xa0399a33247d507f, 0xcd283dcdc3b378ce
        .quad   0xb10315bec03df4b6, 0xab33a311952eab72
        .quad   0x7e4875c10024fa90, 0x158f55158efac09d
        .quad   0xa5e0aefc30ca7163, 0x36b54feeee4016ed
        .quad   0x051691e3e447b1ea, 0xa60f1abc4d71a4bc
        .quad   0x1ac89346fa04ded6, 0x23502df3df06a6db
        .quad   0x01f04c4ac516a6f6, 0x1e6cd28ba71c743f
        .quad   0x1df3dfb893f45712, 0xca102904d75ef0b8
        .quad   0x4c3191a348f6e896, 0x7413ebc7f111a956
        .quad   0x667192f7c7757bd4, 0xf5b4af693b156c2c
        .quad   0x5c743aa8572e4b88, 0x42e5117b0acf2e62

// Row for block 5: 64 entries, offset 9216
        .quad   0x2ef733a299d94d27, 0x31d390a7b919e15f
        .quad   0xc77df2f9a38f8f2e, 0x6dc627c3249837b7
        .quad   0x94a48c479ae52dda, 0xda65393d0f36f83d
        .quad   0x1759e21ea44f64e9, 0xda614622297354da
        .quad   0x67d0b3f285386e99, 0x39bcd2daf35b4e92
        .quad   0x23ec2ffc01a2f8c3, 0x8f5fdf9461ed2201
        .quad   0x22779d5ee1e581a9, 0xe6aa56719e636d1f
        .quad   0xa2721423e0b19516, 0xf54de85ceb5d1b2b
        .quad   0x8caa82483a055bc3, 0xd3e6a75b1016825b
        .quad   0xc51ee99610e01873, 0x7434746b471d59d8
        .quad   0xfe1561e36aceb0b2, 0x3850b49883749bbd
        .quad   0xb6ccc4e34d1b1064, 0x4ecc638a8f0aa28b
        .quad   0xcb6cb90e5f92925d, 0x3eea09ab6aaa3ead
        .quad   0x24b55a9531f48baa, 0xa59af3dc879fd60c
        .quad   0xc99c6ff0b104578f, 0xac3999b0210e6468
        .quad   0x04f2e326da5a7749, 0x1dd13655efaf74b4
        .quad   0x6dd19dc7d697838d, 0x4ab85f2e4b0b89f3
        .quad   0xbe26ecdc9de9263c, 0xe505df3925c22e27
        .quad   0x0950b0cf095daf74, 0x7ca120206ba8260a
        .quad   0x0bec563c748ffffa, 0xa3fe0a2966e09061
        .quad   0xe24b5e89fbaccb47, 0x3016a0b83641b8c4
        .quad   0xc561a61b8045a357, 0xe1ab34d353ebfd57
        .quad   0x0dbd90437e4acc36, 0x51a76d687f23e8df
        .quad   0xd22ad2951541ab5a, 0x2138a108aa7e4aca
        .quad   0x0d3204aadd7aa77c, 0x5be7f6a0a35ee090
        .quad   0x8cfaf7f2a2a7fde1, 0xe02334b41dc6c04f
        .quad   0x6622cc7dab054b5c, 0x99f9f23624a00553
        .quad   0xeaf6573761588cc0, 0x40192e2fc9aea777
        .quad   0x1c30bd7cda189fb5, 0x5c01d3a54d5e4c3f
        .quad   0xe674d19936d89454, 0x608188a109675020
        .quad   0xe14aa5c78bd8783c, 0x1a1df2a344aad049
        .quad   0xa2b1dddc0ca72d29, 0xb976aca527a33f4c
        .quad   0x1e89d62d7fd0cb0e, 0x009c95cb83493234
        .quad   0x2d21f2db905d4594, 0x0ce5dc4f2f708e13
        .quad   0xeb2a922c0f2c6a1c, 0x95cd1259ba7321f1
        .quad   0x498a42f46f2c1e2f, 0xa33075673f9b178c
        .quad   0x812d944f86427976, 0x074eb48d3548c4b1
        .quad   0x2e6ab2b2b08bfd94, 0x647ee57c6c99bf74
        .quad   0xe7703c9504ddbd33, 0x94b4033c223fb36b
        .quad   0xe6284fa962c6dbcc, 0x23692c5b7d7c5d61
        .quad   0x530c9e02c3d16b1d, 0xc583d6cc14e1ed24
        .quad   0xbd6397d9edd557de, 0xdbd0bdbc964559d7
        .quad   0xd46a96a6ab33e934, 0x732180bd884e337c
        .quad   0xa1ed35754ece57f7, 0x709a264e62162acb
        .quad   0xd73ade3b0e36ac6b, 0x42afb2cceb846b8e
        .quad   0x815f027fc60d403b, 0x473d00c3904c4bbe
        .quad   0x62b5664da276b6c3, 0xdb04c4e765c6f34b
        .quad   0xd286c7ce844457fd, 0xb62ff61da84ad77a
        .quad   0x052e968d9d7528ca, 0x8a522e8c3fdd088b
        .quad   0xe64bc7cea5e73771, 0x21c7ebde0bdb6ad5
        .quad   0x40a8d3712e52013e, 0x2d6972c3eb602ab4
        .quad   0xecca7c44cbec2345, 0x761c3378eb53d426
        .quad   0xc219338eb68f07df, 0x8d852af354170cee
        .quad   0x952bbee67a01e8cb, 0x1a903f6429601ed3
        .quad   0x6368ea93ea999df7, 0xa463141c95b476e5
        .quad   0x371efc3f2468ce1d, 0x82fb0ead5c7b1a3e
        .quad   0xa605c9e008407e06, 0xc78d093e198a16ea
        .quad   0x969e6439774dfc5c, 0x4beeb11fa206e31e
        .quad   0x5f32c346c0882d99, 0x890c3e4c5c2e5823
        .quad   0xc9d918fc5ac4ba76, 0xf65a12c25ca454e0
        .quad   0x6b502095aa0d7886, 0xe1643f42bfcab87f
        .quad   0x52d7a41597c28109, 0x5e0dc5e5e594a690
        .quad   0xc3228555d7ed9b2f, 0x2bb5350e837e16c2
        .quad   0x2342158d860c31e9, 0x47fa6a03101049db
        .quad   0x00458900f8fdf594, 0x097b40d51777cff1
        .quad   0xd01275554f7d61f6, 0xfb1d9d1d27adc286
        .quad   0x5d65257e26b9f4e2, 0x60d1e2d6d5da7610
        .quad   0x39534d90992ad6ca, 0x43cdb8436d10a1ad
        .quad   0xd75537716ae14af0, 0x098023c9a18f20e8
        .quad   0x11c675dd2ca90ead, 0x2803135b7361bdcc
        .quad   0x863f0d68e64d7b8f, 0xf3592fde38bdf471
        .quad   0xdb0743f7ecf0db24, 0xe7a1bbaf5703930c
        .quad   0x1a3e24a719699516, 0xa0326304a928025b
        .quad   0xddca3e7ff71a9081, 0x8e734a1b8a6bc79f
        .quad   0xcc3022e580fdd775, 0xf9cd7e00651f044f
        .quad   0x34567c7794bcbbd3, 0xec560d93667f1169
        .quad   0x9814c2f3c921c948, 0xd340a14022674e3a
        .quad   0x9bf9f882b17861ba, 0xd6be4ec099216f95
        .quad   0x50ce02f7b4a92dd6, 0x4509b78bb1382ddf
        .quad   0x017327cb776b942c, 0x9e55730679e80f84
        .quad   0x5e09fd0b63bee64a, 0x2a573e9311c6b19e
        .quad   0x8c31fd8bc39ad024, 0xe65b867c8be8e9e6
        .quad   0x01db1bd07031fdfe, 0xb3b282c0ff453ee5
        .quad   0x2440608dca9468eb, 0x799181961ee24627
        .quad   0x309ab756b0c89169, 0x88ae98ccd4bcbcda
        .quad   0xeb39116a11db83d0, 0x79134d293b8422fd
        .quad   0xb2646056f0e712d2, 0xae996a7478d7677f
        .quad   0xb8942ad8017ab3f3, 0x110062e2fe161ad4
        .quad   0x796426499771d0e1, 0xee93ce469f427064
        .quad   0xf62ce4828a2aba58, 0x04a985c21eaddaf4
        .quad   0x8fa3a93c8a1a20a0, 0xcb755c9c945b0181
        .quad   0x88208654d8232146, 0xb60fdeb8950f7a2c
        .quad   0x7dbe8e4cdecaf969, 0xd10cee54f52b18f0
        .quad   0x7701dd70205241f2, 0x41a968bb81d5a75d
        .quad   0xd0e7783309622732, 0x1b9f1084809e30f6
        .quad   0x4d3d49a83cd531c6, 0xe473e7564170f6aa
        .quad   0x20d806e4c3784463, 0x0405feab746dfd14
        .quad   0x154c4b879a127d8f, 0xf5ae2a891db16a6a
        .quad   0x556100716d635ec2, 0x76e94096e4e650f0
        .quad   0x8680a3cd67a13a81, 0xd5e73b05e7140f23
        .quad   0x91e26608e8ade649, 0xf38839ce0d179000
        .quad   0xc824e0bfe5fbced7, 0xc1506c56774cc2f4
        .quad   0x89574d17f0545bd5, 0xc1002ca0f214f78d
        .quad   0xce7eebe48d008502, 0x3620ba4716037f6f
        .quad   0x96caafefd534966d, 0x2cc0ac785544140f
        .quad   0x0b9e7df79d77ad90, 0xa3601298e9c0e666
        .quad   0xf1a62127b347e43c, 0x118970ad380bc70c
        .quad   0xd33a4d3270ec0d3a, 0x016abdeaae1a359a
        .quad   0x2bf062d4a32c7baa, 0x98dcaccd7ad6f10d
        .quad   0x71e05583ed183a96, 0x5bd890939cf60ba0
        .quad   0xb249f8af10d6e486, 0xb3d588a1a7354c16
        .quad   0xd710c84563be68e6, 0xed1e7a544699cc1f
        .quad   0x2f193b60951d6624, 0xe21208e98a51adcd
        .quad   0x8842faadd0dd9013, 0x3d9bbc45168e5a66
        .quad   0x3cb4d53a9593cecf, 0xfe40ed0184a358bc
        .quad   0x033e0d68dc47e3fa, 0x82110480a042e24b
        .quad   0x5ae78b051b456732, 0xfaf42f406ec513cb
        .quad   0xe1d861851c318a11, 0x6880d7746764f4bd
        .quad   0xccb81b577b7beb4c, 0x9a3ca2eb2bf24aa8
        .quad   0xa58404e7d7822126, 0xc1a29e5bed63c48e
        .quad   0x299467a99353d5d3, 0xa5ec29fd9cd42754
        .quad   0xff31739f993ed561, 0xb79916600e662e63
        .quad   0xac1a64291182794a, 0x7e775fb5f60daa26
        .quad   0x93b71bc6fc57d4c4, 0x6480657ab577b61f
        .quad   0xa87a1dca84c9b38e, 0xd969416989d3489f
        .quad   0x120f31ba70e51147, 0x77ea11fd562773ca
        .quad   0x5f584646794e7a02, 0xc6c9004fb8a49e9d
        .quad   0x51ee69d160eb2632, 0xfec87c347099744b
        .quad   0xc212c54f42327603, 0x0fb4d65f24b4c5b5
        .quad   0xdc6839e5ffe8a68e, 0xd69dd7047679d2f3
        .quad   0x4e51a9116d3d3bca, 0xbe3d4beeeeebc84e
        .quad   0x20079e74c487ff8d, 0x6a78eead5fa8c7c2
        .quad   0x98e1bebeaff6d2ae, 0x63fcab3b90ba4130
        .quad   0x8179f4f69630e8d1, 0xd0c0799bc02c99ba
        .quad   0x5706effe87741063, 0xe7153d53296e077f
        .quad   0x3667c9cc2826eea8, 0x94966cbc57b40217
        .quad   0x3f3ef57b75d9f7d4, 0x2a40a10d619edbea
        .quad   0x664de70a4ddc5158, 0x05bdfacb42220dbc
        .quad   0xb84e9e707508c33e, 0x83c3414dd2da070b
        .quad   0x4cb7b038beba12e1, 0x3c0dd850a2bc2ce4
        .quad   0x1256747991bd9786, 0xf585b98f1af7a2e1
        .quad   0xb7b0817e4a879674, 0x2fe2346edb58704d
        .quad   0xdf2b0a3cd65d7ee3, 0x4b49c8cf1ca0dd63
        .quad   0xc23b57583c235ada, 0x900986fd05aca512
        .quad   0x82d5866118bb02bb, 0xa7ddf30c3815157f
        .quad   0xca75cf1313bdbbb4, 0x26acb0f79c37072e
        .quad   0xdef8feaa7b118e0d, 0x12eb3057f9632604
        .quad   0xde3d7a30cddd6f6f, 0xfc8d0c5e6d0226a5
        .quad   0xbe13553bcc5d8e14, 0x1bf0fbc5b3a1625a
        .quad   0xef4a29d4d9f55393, 0x7047b3afb397ce0e
        .quad   0x8fb5222afc777cbe, 0x233a48b43cc72675
        .quad   0xb63d8254292a20f8, 0x61f960ff581c0d13
        .quad   0xfab6481075911c61, 0xb9c764eabba2a29f
        .quad   0xaf5d3bed3bc30c73, 0x725d669795f0f831
        .quad   0xfbcd35e3176077f4, 0xc6e765980f379c82
        .quad   0x10186f71f1e5abd1, 0x3e79357d7b29e977
        .quad   0xd96ee2846e5c141e, 0x714dbfa70a6f7fc5
        .quad   0xf68b935de3531811, 0x68f49507a5f8e6c4
        .quad   0xaa9977915a732f71, 0xa7a250c1e362707a
        .quad   0x522f5dca83179069, 0x16828ab956719ff8
        .quad   0x09b652b3319cb0ec, 0x7ddbc4eadc25880b
        .quad   0x10f5ac896d470d23, 0xe8e2084d7d84aa70
        .quad   0xabe909997d9e39e5, 0xdbd9dad02a091c69
        .quad   0x641086a788c1052e, 0x0c334d84d62dde3f
        .quad   0xcaf09f3ebc5076a0, 0x70928aee3bfa1a1d
        .quad   0xa2b366f472053329, 0x3e1ddd4ec07dc71d
        .quad   0x85d8ca0d1373657a, 0x0eb3bcafb7df301f
        .quad   0x2d7ce9ec5fb48891, 0xa2af96d8d177d82c
        .quad   0x7351fc6aac6c3169, 0x581c153f78cbfaab
        .quad   0xd6ccff40aeb77ba6, 0xcf006e072469317f
        .quad   0x66511a50e2932cd0, 0x7a433c30b4d21184
        .quad   0xa9ee2de188a9f0aa, 0x63f960a2c13a63c3
        .quad   0x57cdf496b5e20a82, 0xf49824c4d9f37b7f
        .quad   0x3d240c4f1fbb008f, 0x69ddb6acb9ba2ce9
        .quad   0x9fbe8ce88610fe5c, 0x7e683ab4abd48e28
        .quad   0xe30b6cb84f2e7afc, 0x8bfea00368005d81
        .quad   0x9bcc4982bf9d8c6a, 0x9d82c40bd333d525
        .quad   0xd6a7ac2d1ac6a8e1, 0x2da64a74b7c9d171
        .quad   0xd5aa36da596e25df, 0x3790fceb723ba26b
        .quad   0xc5d6d75ce66a6aab, 0x9d471cb1258d7fbf
        .quad   0x551e7fafb540456c, 0xb51f3596cebd53ca
        .quad   0xb2dd0035c72a5bdf, 0xf4e5163d328e7d6d
        .quad   0x6fcf5761c6cb2a06, 0x7be9a4fb841c5c59
        .quad   0xc4e78bd4f473a8e1, 0xd4e7a3e32c792dd6
        .quad   0xf109f4f997ffa1c9, 0xb5ae14f6f6273bf4
        .quad   0xe4ee416549a19d17, 0xd6a66203df063f56
        .quad   0xa6d216a2e5fdd856, 0x8b5c5df02070ac79
        .quad   0xd754332a0200fd8f, 0x02bee60f751927d3
        .quad   0x2b6234743d401f8b, 0xb6f17ab7add1bfa4
        .quad   0xc069539cdc50ca99, 0xde0a887b086558e1
        .quad   0xf4749bc5db061158, 0x5012ec884a984eae
        .quad   0xbae3187b0c4ba0ab, 0xf4552a3e42047e9c
        .quad   0xcf703777102a62e8, 0x52f6ec3556a3cd4e
        .quad   0x22792e44dcd52811, 0xf4e56dae2de50226
        .quad   0xa22e845f7baccbd0, 0xacfc878d4cc24dc0
        .quad   0x7ea97534eb816193, 0xab1dd701eac3f7e3
        .quad   0x20a05ce8bb22c5df, 0x1dea7667bf5c6924
        .quad   0x48f7fd015126ad65, 0x65d53004c6da38f7
        .quad   0xfa4a65af18f4e9b9, 0x799ad86707acbb2f
        .quad   0x740c7e2f9b978a7f, 0xcca045c3d8e468c5
        .quad   0x3f36b7b1379aec07, 0xa0c35240d8f77e3e
        .quad   0x9f11860f34010731, 0x49001c78bd017819
        .quad   0x98112ece51c3322d, 0xbdfa581c819cbe97
        .quad   0x71caf53b0b046ab0, 0x1d46b602a2738a4f
        .quad   0x1705d937015f7ab7, 0x3cb12fe592a4c788
        .quad   0xa0396f32d9143900, 0xb847e5a8399c83df
        .quad   0xb038a42fc689f055, 0xda7148b698d8516d
        .quad   0x0a93458d15b2f5c0, 0xd7d62418adda93dc
        .quad   0xdf8c5612d0aa1671, 0xa33a4d32ae263682
        .quad   0xd145e3d42654d1f5, 0x7ad62101f0416281
        .quad   0x7c1a24a9d7cf0f4a, 0xe8a989f37ef0c3f0
        .quad   0xa48d9ebbfecfa721, 0x9303ca1436022420
        .quad   0x99b69fbeae34c185, 0xf089cd01c8bfbeea
        .quad   0x3850343b61077964, 0xc26c38885091514d
        .quad   0xe287e38672dfd8fa, 0x366424d15a150596
        .quad   0x109a72181863ed82, 0x3c5549d9cb16f414
        .quad   0x70af4142e7b5b4c1, 0x7d5fcc87315da417
        .quad   0x11d8c94f6865121f, 0xaca2a560533fa6f1
        .quad   0x9ca742339a918937, 0xb00206ba40f89f50
        .quad   0x56f259857a97ef9e, 0x45f8b8bc99fa777f
        .quad   0xec00bceaa98c9479, 0x77194ef5817c093d
        .quad   0xc71e5c7b4725eca8, 0xc08b6bb4f6633bd3
        .quad   0x9b15fe766b41abc6, 0x289ad6c902f9bd0d
        .quad   0x6ab32678f4eba934, 0x68a41b89720a861e
        .quad   0x24d57173e507470e, 0xff2902658ca4f308
        .quad   0x7f920ae74acf83c2, 0x852ade5e9d2f6019
        .quad   0x619ecdff0773ee1b, 0xef14cbae32de6262
        .quad   0xd22d36a13f2ee299, 0x0169adb594e35361
        .quad   0x3aa79a70af739fd5, 0xc546d3181f5e6724
        .quad   0xc9e2244269bd1ad9, 0xb664e7e90cc6fe0c
        .quad   0x749591644ac27f1d, 0x73fff4d3e8af648f
        .quad   0xcc6bca7ddda487e6, 0x5adb416635178bd0
        .quad   0x69a605ba63eb2757, 0xfd6c13d02c9e54a9
        .quad   0x1521668995802fe9, 0x9826dc98109505d6
        .quad   0x107f8492f2fe3592, 0xe061ec3d977318a4
        .quad   0x57dac2a23699040a, 0x507a03b26d294239
        .quad   0x03f4f3b03cd6c56e, 0x9bee029b5b166a33
        .quad   0x2b7d9f63dadff589, 0x9e78bb5d78f1b0eb
        .quad   0x0b8605432b2e7e6b, 0x32fbb16d467191ca
        .quad   0x657f50fb5ebd995f, 0x19839349cb15564f
        .quad   0xfb9a26000cd8d678, 0x0d2a58044af4be7a
        .quad   0xfc387008e6d3f6fa, 0xe7e52cd4eca5ff56
        .quad   0x9eb212efae368344, 0x4b869beb499a36e5
        .quad   0x60ac3bf44a6b008e, 0xc5e001132cf37f2c
        .quad   0x2d7de7e67552ff05, 0x07409c79cc16fd40
        .quad   0xa7b39ee6642b663a, 0xb81d31e2b3f3d6da
        .quad   0x57f1e126594e0ad2, 0xfd80e66b4353e4e1
        .quad   0x4f04e8b53a087b52, 0x77e3e0cf0bd57dd1
        .quad   0x27557a8584c6dbcf, 0x1daf5c6ed40ca045
        .quad   0xa1ff4cc005d0101a, 0xe1d62a93e2f5ad9e
        .quad   0x1b27fa42761225df, 0x5dd94baac65630ff
        .quad   0x7680d7eab21b29e1, 0xdb2c0ed84187bc1b
        .quad   0x15f7898590d30b1a, 0x833a7fd3ad614683
        .quad   0xd708d5bf85c3950f, 0x980d5fa569ee96ab
        .quad   0x0ba92c28836e2ffa, 0x5f56d90f74a60973
        .quad   0xfe070bf3fc02b599, 0x916e493d9be5750e
        .quad   0x1e52140355c0c08c, 0x99827345d2600c8c
        .quad   0xe43ee9b6f50e7c72, 0x3743713b2316e051
        .quad   0x743ce8b9e026a5fc, 0x4c696dd39ed4012d
        .quad   0x3bef436ec7d47543, 0x3470d30a1d06035a
        .quad   0x881fe62676b7bce4, 0xa0329964e7b91674
        .quad   0x1a646ff573a8833f, 0x999b2462050fbb48
        .quad   0x9481e2ea17d3f8b4, 0x074c650c1ac23cb3
        .quad   0x6e6507ce4bb58f67, 0xa990bd9059468268
        .quad   0xb9e423cb7e85510a, 0x02ec4b9dfdbb7a95
        .quad   0x926025d73035afc8, 0x8d3c43f84c441bef
        .quad   0x60c158a89a7ccd3b, 0x3f84c03ed635f991
        .quad   0xe169a9bb260c3548, 0x08ce18e8f4d964c3
        .quad   0xf448bd3677ad1059, 0x786a6655a06e6922
        .quad   0x11f360a90129d030, 0xd9277775988d300c
        .quad   0xeb33fa8f369c0952, 0xb7e6750ff7d5c975
        .quad   0xdc2d5da2b2107e46, 0x76c5a6607ae425f4
        .quad   0xf4a7096706e94019, 0x0806668f0460d62a
        .quad   0xda5b7b2656c9edad, 0xef5a34884050f700
        .quad   0xfe7b6b3985b048f4, 0x0bacba1520b61bc8
        .quad   0x0b186651593404d5, 0xb154e7b3957cd93a
        .quad   0xdd6e383d79b65da3, 0xa5016a49e2b1d619
        .quad   0xa5a5525c443ae910, 0xc8e92c1197742e70
        .quad   0x85e5b85811b7e9bd, 0x332ea701b4820338
        .quad   0x2560593073124fd1, 0xa8a6f275a3bb964a
        .quad   0x080bf6130a2b555d, 0xf7666fd1ece5b32f
        .quad   0x8400cc6629e7eed7, 0x0d23aa854b107478
        .quad   0xac01bac499d1e66a, 0x5e98c1221e154b99
        .quad   0x856d5e6c3c7b0c4d, 0x2c5954ac4ac4bf45
        .quad   0x8cc9e9bc747c6691, 0xcb19e64e0993e668
        .quad   0x49d375a35be16619, 0x6b69c57f917a01f5
        .quad   0x4d54d5905dd4824c, 0x91c5749b7ed0f051
        .quad   0xb42ba1285a60b4de, 0x9c02928660f2d910
        .quad   0xea96592f1b07d814, 0x909befc6caa2b130
        .quad   0xe07bee0470d8d1ce, 0x4ff1f169038ae16d
        .quad   0x6674666924b45ec1, 0x8caf16e32f019211
        .quad   0x49cfa52023475cd4, 0xaadd64b65ecec300
        .quad   0xd75b7b2bee559f3a, 0xa8a9202ed4fd2cd8
        .quad   0x5e930af108d41bd3, 0xdf089e862bfa46a7
        .quad   0x0f03fdbb7ca52957, 0x07e9fcb81cd28e81
        .quad   0x28e41d0720af168a, 0x927aec49dc1877d4
        .quad   0xdf08a5eb20002248, 0x3efc17d600a8aa22
        .quad   0x2741ebf7460deef7, 0x94cb30142c0cc995
        .quad   0x5f116a503546b107, 0x029c684ef2df5b6f
        .quad   0x0b2bbf1a581dc623, 0x0521c2c045fd6def
        .quad   0x7f6ed8ce73042ddf, 0xd6ff916a5fb6c10d
        .quad   0xc3535d9d1d18b006, 0xb71d813837d2c24a
        .quad   0xe73f1499e3f86653, 0xb225936e72069463
        .quad   0x5b5244208f267faf, 0x447c5ab075fe9176
        .quad   0xae92115cf0f5d8fd, 0xfb38f5a167672de1
        .quad   0x1d62d3a7911a3937, 0x7e22c7c0a6618ea3
        .quad   0xde3dcce4f57c6ce7, 0xd41e0ea60eb06296
        .quad   0x28e6d39e11dd42c4, 0xb50a8275dd2b8a19
        .quad   0x51d3bde6e883ba80, 0x7e2e1a93517aa189
        .quad   0xd52686a2b55fba43, 0x3699f7619902a367
        .quad   0x18085b02315730f5, 0x75f12be32234d0ff
        .quad   0xf8639ad6207e9cd9, 0x76a042b606edb6ce
        .quad   0x0963f21ea46022d0, 0x50e90f5eaf15082c
        .quad   0x8bde8445a070e293, 0x6c5dc748c45388c1
        .quad   0x64ae4225af988ade, 0xc09ea12f3d15631e
        .quad   0x6ec52e863f88eda1, 0x76e987f63878678e
        .quad   0xe45fe3acbcdd6d30, 0x66f3d8696bef2070
        .quad   0x266b39aedce17e0a, 0x10ccd7eab71a4056
        .quad   0xf2a0208669bae9e5, 0x33e87ee3f15583a7
        .quad   0x9f78cc2c446cded0, 0x73a76eb55baceff0
        .quad   0x6587c09ad3e1a680, 0xb2f8564c61c1302c
        .quad   0xd9f17b72c756110b, 0xab0bf4006d2f9940
        .quad   0x28b057e0cc2ffdfb, 0xd44854e0c44e4006
        .quad   0xd6d276be412f1980, 0x7a7cc5ba8f0ef2c2
        .quad   0x8e9070e09a36719a, 0x46b421d3f858d9b1
        .quad   0xe2ae01fd5052302e, 0x0d4c2fdae8278865
        .quad   0x87d44600e0e957f3, 0x920c8fe0e79b0773
        .quad   0x709e819713c328a1, 0xe47d103d09a1ebb2
        .quad   0xa73b04ed317da31c, 0x4e87e530b7a6c09d
        .quad   0x15f1f3c9e8816feb, 0x237b88f496741aaf
        .quad   0x00d4e2d03215476e, 0x81567a8d2de3c062
        .quad   0x1586c9ca703d6bcf, 0x47d57ba415b9351e
        .quad   0xb5f4bc5cbe7695a4, 0xecca79cc29ced718
        .quad   0xb892a1e018ab6a15, 0xe745d4d880bf422e
        .quad   0xd8d94a010a6ec738, 0x5ee9395bf4d95794
        .quad   0x5c9c88302702e8fa, 0xdd1c0f047ad9be2c
        .quad   0x6e198a41a214b290, 0x00c1e942aba3f576
        .quad   0xc298dab9d1192def, 0x2a74d23c8b768285
        .quad   0x2b2bee4716160680, 0xfad598b7ed46e2f3
        .quad   0x47826fca4d2c8402, 0x66874b54570fe696
        .quad   0x8c20ba906a16b7ac, 0xa3a83108fe86f178
        .quad   0x4219c49c4975784f, 0x3ae6f41613321c9b
        .quad   0xb4a7a99f118fc3a2, 0xd0d75dbddee64916
        .quad   0x37a695491217e093, 0x49c4ec92d0ef8389
        .quad   0x4ce61dccad2f9373, 0x8e20258eb0a432b8
        .quad   0x2a0c509f697df460, 0x4c951e0921349b7b
        .quad   0x66edbf589286eb8b, 0xbe072b473bdb4740
        .quad   0x3bd9b88bdbd5897d, 0xe83aefe989a6d3e4
        .quad   0x3e38ff30cb19ef0e, 0x1ee81216e1023503
        .quad   0x5d863fe7b62b821f, 0x586c52d18bb0b73d
        .quad   0xb37b56326f7784a3, 0x625c9f26ad4df8a4
        .quad   0x21e7060080482356, 0xf590de26cef77553
        .quad   0xca95309aaccc692d, 0xd2a5b9ace7fb3ce4
        .quad   0x065fb832bbf057a8, 0x78b5755f7690cd98
        .quad   0x42dc24bfc58d3bc8, 0x5eaa656508eaae64
        .quad   0x32a597270ea117e4, 0xabc9eb753cc5d923
        .quad   0xb146f04024e4bc5e, 0x080b57c401668610
        .quad   0x73d6d0e865836138, 0x3ea5cdec6b632aa1
        .quad   0xeed5320ddc83d6d1, 0xeca083105e75c19e
        .quad   0xb7025084e94a1c85, 0x7470c1273c891301
        .quad   0x412e689640a997a6, 0x4415c2df47188296
        .quad   0x9eae93c671deaa2a, 0xa9bee491e61c2e90
        .quad   0x02ea58875a8ddc1e, 0x550bad77dc31f65b
        .quad   0x1f627003fcdfd76a, 0xae16cde896287e29
        .quad   0x99b5e42688933437, 0xcb1835b87cf8a634
        .quad   0xcf2f880b4b06a841, 0x8646243e62d82382
        .quad   0x0ed1ba4a61aa4969, 0x6d1b505ec3f72a65
        .quad   0x2db0f539092554fd, 0x1ea8b693e91d5088
        .quad   0x776843c6b5e5ba4e, 0x256c2462c2cd1a03
        .quad   0x6272f56911db0639, 0xf02a596995abd278
        .quad   0x53d3fe42f520d54a, 0xb9777e6daa3c9975
        .quad   0x6a9fde2fa5345d05, 0xb93d6b0c9114accf
        .quad   0x0e5ad20dd9bb3d33, 0x2bc03862440d57d9
        .quad   0x47500fb9c4ea9d7b, 0xfc58831c893b3829
        .quad   0x860a424d34491359, 0x5fbedda069b619ef
        .quad   0x2b73bf8edf1e4b1b, 0xdfa63bad401d0b1a
        .quad   0x09fe373e7c92f417, 0xf9f579bb6e77b922
        .quad   0x3ec8faa6a6abb623, 0xc2d0630ff2ee6b4e
        .quad   0x4785344b216f4d05, 0x655ad2759d72368a
        .quad   0x8258f7c4abeee5ed, 0x94fcd765c40d5724
        .quad   0x58caae4daa827440, 0xd6f7b54119007ea5
        .quad   0x52e08d3c40793917, 0x89c9f7273bc40d63
        .quad   0x1cda5c60d676fbdd, 0x0466f5bcc1fab0f9
        .quad   0xe4ef1055868054e6, 0x89c113398c63bf76

// Row for block 4: 64 entries, offset 15360
        .quad   0xdf998320f7389054, 0x3ba6409a9ac80504
        .quad   0x0b26a6839254b908, 0xbdfb2b40ee1fc3d1
        .quad   0xf98cf35fb6bd2bc2, 0x7e0c6b265e0552a8
        .quad   0xb9a9865640503693, 0x404e05e8c203f4f5
        .quad   0xf4a83d97e81bb58e, 0x26f45c48ff1c41e3
        .quad   0x4fa4704c7561cdce, 0x261596a152dcda97
        .quad   0x2ef1b1f9c5115c74, 0xfc6dcf2e9e3604c1
        .quad   0x33497d6f9dc1217f, 0x94708d4d496e96f8
        .quad   0xc2a7df3989349688, 0x5970d44ab9d1b3ce
        .quad   0x8acdacbb3f8019fb, 0x5d90b3cdcd06d1cb
        .quad   0xc058605526b0e7a6, 0x6a8da002894070c9
        .quad   0x20304538a0b0f84f, 0x490bf208ebd8cc3f
        .quad   0x83bb88e2d6066f69, 0xc3e27f4c4a4d1d5a
        .quad   0x7856ea33c060079c, 0x5d272db0c1a3d611
        .quad   0x5e94e9716fb2958d, 0xc271214830923ca3
        .quad   0x23118d0b1b920c64, 0x320ff71efe70dcea
        .quad   0x382db64d880b4cdd, 0x264cb8b77dcf7a7e
        .quad   0x720150476647b868, 0xf0b13bc707416c02
        .quad   0xb26b2b8369b1df34, 0x49232c2c9c5de976
        .quad   0x36cbc2e493d9ddac, 0xa70f7c3760a631ea
        .quad   0x3f7980a0444b1fdb, 0x37eee218042e56e7
        .quad   0x255e62d56e459eaf, 0x217b7b55ac9fbd6c
        .quad   0xdf6017119d9aa064, 0x9f041aeffaed4e0e
        .quad   0xd62058af4c13d71e, 0x6967195de286d6e9
        .quad   0xb51facef5ac1d447, 0xcecd24787b47b994
        .quad   0x4cbee71b08a6b90e, 0x7d4346db4d6e8e18
        .quad   0x0278020b0594751b, 0x400f1e281eb8575e
        .quad   0x7d9ff5b9f8252a7a, 0x186d2384b5c5a943
        .quad   0x943bbaa5ece529ba, 0x020b08a621c72c3c
        .quad   0x98534a5f5b9f2236, 0x1a93833509a5fb2a
        .quad   0xfaca53987c8adeed, 0x96d05f85a9f7147a
        .quad   0xc8a620b895ad8d99, 0x85c52393d4bf0330
        .quad   0x32f23ce5e90d52c9, 0x659aac3be6e13435
        .quad   0xbbcc5b796233b81e, 0x416231787a2914bb
        .quad   0xe6cdd19036f014d6, 0x0831797a8bb43593
        .quad   0x265c1313fce9b7de, 0x098c324095aff74a
        .quad   0x3e95937c1c8b78cc, 0x3aa952fa07884c63
        .quad   0x382ce46d87301b21, 0x9dbcdcd2e2f1f36d
        .quad   0x2d01eb9f9de1fd2e, 0xce1c3bc566bf6be9
        .quad   0xe028b90f30595aaf, 0x96013963e8e359b1
        .quad   0xfbed2c14606b9d62, 0x48397040447cd3c5
        .quad   0xe895b6dce0b90deb, 0xf8c504ff85498031
        .quad   0x77655747efde97ea, 0xe712c79ae8727211
        .quad   0x450f272152c49d8e, 0xa1af53c9c07868fc
        .quad   0xa2f602ce7810e96d, 0xd104d6433b45a624
        .quad   0x96833fc78bfd1cf0, 0x440ca7c09dc9321b
        .quad   0x26286da6fbb972b0, 0x03b905e37c5d4aa3
        .quad   0xa060d725a8c6dbe8, 0xa001736e436d3d8d
        .quad   0x02853f1e8d470643, 0x65f3cd66bdeb100d
        .quad   0x57b1da28efa57322, 0xd7ea2329e41b728b
        .quad   0x3bf10795903af0c5, 0xfd2be7c7ebf8b522
        .quad   0x1c130d039b3cf1b9, 0x8be660f87af1ba8a
        .quad   0x33104882e580a5eb, 0xf988fd8fc4de6fba
        .quad   0xf5c47d70bb256f70, 0x49e09b6555a96b9a
        .quad   0xb1b60a5934fbee5b, 0x2de1bf5ab49d9c8e
        .quad   0xba0ccf1cfd3c5290, 0x1191e718a1b5d02b
        .quad   0x9bcd372c0583b86c, 0x6ae82b8b74d4ccb4
        .quad   0xe8dd1d97bb7e0a2d, 0x11e41496b17dea24
        .quad   0x1081ec013bdba1f3, 0x4af657ac8c81a12f
        .quad   0xdf9b16cd49eb70cf, 0x8b4ffab685e288be
        .quad   0x1e309a4a674693cd, 0xfd604f05c78736a7
        .quad   0x9cbc47d43b874bba, 0xa62c319480bd2968
        .quad   0x13c4b4bd8d82be7c, 0x99cfbcc44d7a8af0
        .quad   0xe032b3f26abfb35a, 0xd185db389f32e33b
        .quad   0x15290dc00ad6c2be, 0x015faab985c778c6
        .quad   0x0f4fa01a4eb33362, 0xa19369fae6f64ec2
        .quad   0x674c85e8ac70966b, 0xd770f825aeb6d9a6
        .quad   0x4cf51849fecc9f5b, 0x7a7740a5bb14aef0
        .quad   0x4d70efe511ee8a44, 0x529b0e97042fec4b
        .quad   0x24083ad154c8dc01, 0x3737ed960e077a08
        .quad   0x0bff8d6e30b0bccd, 0x899e74f4253b2c24
        .quad   0xcba7138877399951, 0x0cb07bd378dbc7a8
        .quad   0xb8793777be194bce, 0xc7e0557cea5e265a
        .quad   0x51696d464f22a187, 0x34f0455f3b03bf69
        .quad   0x35841aa0ab97beec, 0x4282927b1487e029
        .quad   0x988f4625afc69be6, 0x5459f1b8c5973679
        .quad   0x327dad9abdd60057, 0x14a118d44429aa46
        .quad   0xf355d824ef5d2b21, 0x291c2f1be3010ed5
        .quad   0x9b77bae2f9a51dbc, 0x194a1a04a68ea835
        .quad   0xeabe2971d64b3770, 0x4ec7aa758022dbf6
        .quad   0x19d79704aca0836a, 0xe9214bb27e6dacc8
        .quad   0x2fe7ef56e9762149, 0x604fbe8efeaf861a
        .quad   0xe208a98ae07d6bca, 0xa66fc4f3be909b46
        .quad   0xe55a2d06d5674210, 0x40f1e4a8e34a097f
        .quad   0x1217f59851f1e628, 0xc7833d7cd5d7b705
        .quad   0x670adbe9178eaa5d, 0x4e30529b1dae7e4a
        .quad   0xc94bf5a255fd8df6, 0x1b74792c1070d1f1
        .quad   0x3aa87823d5f319c1, 0xb8d927dbee4ed3fe
        .quad   0x25bd350b69d909de, 0x14d52bea7cabf075
        .quad   0xa650e3c48b9069ef, 0x424968cbd7c66863
        .quad   0xfb6d17987f2e94cc, 0x303f5ab0a8901057
        .quad   0x47b4059c7b3b2010, 0x865c1cae26cbab69
        .quad   0xc17be4c8369b95b8, 0xcd29d04618fdd280
        .quad   0x60a9d623eea70ac3, 0x39782a814724014d
        .quad   0xd1b7a02a8e128c99, 0x73e7b49e4f482a58
        .quad   0x37aecf4b987721f4, 0x02925c4d4036484b
        .quad   0x798e63c4301dcafc, 0x8e8e013576095b04
        .quad   0x3caaac7bca596974, 0x3010bfc65e2d59f0
        .quad   0x89a4c53463553763, 0xaab0cbbd03482e21
        .quad   0xfe00c39e3200e5af, 0xce1023aef8809d5e
        .quad   0x82f3931738e1a9c4, 0x16e1af38171797df
        .quad   0xec8440f3bc357cf7, 0x7240965e9ae0a6a5
        .quad   0x2b25f0e38bbfdb00, 0x5c1b660aa9c24874
        .quad   0x6642ead3da284da0, 0x3cd46c805fe567a7
        .quad   0x90e2896edaad4adf, 0x7ac150b5cc2ed17f
        .quad   0x6c1499ed76536f92, 0x5daf108cadf8040a
        .quad   0xfbcc376a1bd82d88, 0x22a3f76500737d56
        .quad   0x7ad17f8308ee1bd8, 0x7645245c697014ec
        .quad   0xb4ecff1a479be5bb, 0xc8d36d0edd9ef380
        .quad   0x5f9eb83572b1c018, 0x8f45ccbffb5386c6
        .quad   0x993f84fb1aadf8c6, 0x7cf75ee2f3e1cb5f
        .quad   0xb52db73feafbe522, 0xc02aa498423b9391
        .quad   0x991912b4fbd74616, 0xcdad6abdb86ebcde
        .quad   0xc0f42646a8a1e848, 0x68dff7cec3673862
        .quad   0xf9d9441a642fc117, 0xb69b511a8a3b5ddc
        .quad   0x6a0cc729ba99e54b, 0xee9249fedb708077
        .quad   0x3092a87130f9d7aa, 0xf453fcc422f78722
        .quad   0xde937dc620ef2c40, 0x8b15e374714b25fa
        .quad   0x1d3acea3a91e5880, 0xba77443126fba1c5
        .quad   0x87c96d62d5be8dd6, 0x5d0fd68f0fe7b65e
        .quad   0x5f7ee28435b00e1e, 0x74fe205160b16bcc
        .quad   0x8cbb18c75f6a83ae, 0xfb95dd482e3c4040
        .quad   0x451afe929ba38c6c, 0xf11d502a1afc0254
        .quad   0x4ddf2685dc93b6e3, 0x0e4c54bc2fc9f93d
        .quad   0x0960ac4f73609292, 0x96c22e72ce5af2af
        .quad   0xe64a719bcfa9aaaa, 0xaf2e410ac37278d1
        .quad   0xa8f342a7e8226556, 0x2f04d32064eafca8
        .quad   0x60dc9409d6d89def, 0x28f7352fd9105dd0
        .quad   0x7301af6b7d4cf299, 0xa53e29204f565595
        .quad   0x52ca12bc78bd3151, 0x086b3a1bf09ad811
        .quad   0x2c82b8248048531b, 0x99e58a41d00a7c08
        .quad   0x13cde5252764f0f7, 0xd8f0aa36ef47a413
        .quad   0x85cf2304af39efbd, 0xc7c13a011b4bdee5
        .quad   0x3b3c7ac7f9f56fa2, 0x1c1f15cad96151a7
        .quad   0x51806ed5860ca063, 0xdaaade7b69cd7e85
        .quad   0x8bd8f11442ce9ab2, 0x607c386733476077
        .quad   0x580e779b37f10920, 0xed7b53241742a0ae
        .quad   0xadb51ce3afa1e2e3, 0x27bbd938235e23e9
        .quad   0x08f967346d42d1c9, 0xad1de00e7071e8d9
        .quad   0x8dd50f8a35205865, 0x89215a828bb00d22
        .quad   0xd8345d32a7e87632, 0x024dde3af3830c02
        .quad   0x22089fdf81e55966, 0x955176fb1bd9b623
        .quad   0xabe7264a3165cf80, 0x5a40296ff928bde0
        .quad   0xab27138aca5edd9d, 0x302510f86f9c2847
        .quad   0xffaa6f6f8cd7112f, 0xfd5efe9891b5b052
        .quad   0x817e4a677bba3141, 0x2e278013338e9e4a
        .quad   0xdf27832d0c082e10, 0xaddda9cd45868513
        .quad   0x79bee984c8712deb, 0x31acf7bcbbb41411
        .quad   0xb249e43582348d7b, 0x958b1b79fb5b1b76
        .quad   0x936ff16d55407428, 0xc317d1749b36481f
        .quad   0xa620532e04e0a738, 0xee5e1da0038f0496
        .quad   0x8d5373b77e96847d, 0x8e89e2c8991dff55
        .quad   0xb5dfce047312c4be, 0xf4afb7b69d0cba8f
        .quad   0x638085d2f74895c7, 0xb6b77486e9dc2cee
        .quad   0xb84d5e788c6244a9, 0x0965c387ba6e3666
        .quad   0x5f484ce8751fb10f, 0x4cfff9acc339a083
        .quad   0x6424924c13860efc, 0x616eff2eef10e24a
        .quad   0x6553e5ae385b6a4f, 0x07df6de04cce9c52
        .quad   0x4e8e94dd4ceefb09, 0x94d2775075729c55
        .quad   0x8bd847f6377a57e3, 0xda4ce09182978d28
        .quad   0x02a3092a8ae17b56, 0x7aee3b2c27d139e6
        .quad   0xedfded9b7def83d1, 0xea6c77a53f1e3616
        .quad   0x6bdf2c80ed7ae5d4, 0xba0d904553764bb7
        .quad   0x3ae37559b0bfc19e, 0x4c31f41ada56c808
        .quad   0x897acaa83a9186f8, 0x83a96953d7d8c66a
        .quad   0x378cd2c5ef72648f, 0x47e68b6d6c38e1e8
        .quad   0xa07e973b65600623, 0x63f675cd00d2859f
        .quad   0xfb7d76cc17bdcd25, 0xd02165ab2eeca96f
        .quad   0x4ff4fdb8563e446b, 0x82ba063124352f10
        .quad   0xc3e4abcba39e5d76, 0x1c7cceb9ba513e32
        .quad   0x518793b30bb7beec, 0xe9ffdc8ce79fb05b
        .quad   0xb5d80068281db19e, 0xa1a04aba1c8403ff
        .quad   0x8629730a5802d10e, 0x1f595246a21cd460
        .quad   0x0f9f22f699fcd589, 0x19ad037afce82dbb
        .quad   0x8db7ff7a5af01238, 0x4c9df8b215afc1df
        .quad   0x139531903c37a3a4, 0xebb762ce2a179ecb
        .quad   0x832d67ae5d408729, 0xb1c4b6bf688788d6
        .quad   0x48182d0b0ea2b474, 0x52c36e16b1a9f499
        .quad   0x97cb04cd500ee14d, 0xe887bc4309ebb699
        .quad   0xc1d0c8ccfe59d189, 0xadf707f94aa64644
        .quad   0x67afcc94fbddc9b5, 0x39395e6d6f279235
        .quad   0x5303914f74254e4b, 0x2fdc73eef570d357
        .quad   0x79aa89babc4b7dae, 0x3bc4e13016ff92e2
        .quad   0x5c2ec1569907a281, 0xc1615065efb8d6eb
        .quad   0xfebae97583bcb371, 0xfcbc9ab284c53657
        .quad   0xeae4aeb7f4d53312, 0xaa04a5f17bb2d216
        .quad   0xbe95b643c2bf18bf, 0x6b13fffa35e7905b
        .quad   0x34386d5ac0c288d9, 0x9530e15fb703bdc3
        .quad   0xc2fcc6102495037e, 0xb3413eec21a959eb
        .quad   0xc6a293fc4626cb17, 0x3d2d404232697ea3
        .quad   0xbdc84d2fdfa164c1, 0xe439f00427d017d6
        .quad   0x8f930930c02d5a9b, 0x7448d9481239325a
        .quad   0xc45a016bedac9e4f, 0x3f0baf190485b32b
        .quad   0xf004063ef9a90e91, 0xf2f26201fc45b4d5
        .quad   0xca36e6a5838dadaa, 0x23224d2fdf5ee3d7
        .quad   0x73acc02ae48c9335, 0xdc6c4fd9c4c976b6
        .quad   0x5464647169b969d9, 0xe52bb0c5b32ad367
        .quad   0xbce64a75e0831784, 0x3ba0aa184cf2a057
        .quad   0x7cc2f5c6c0023e62, 0xd8a9210338456263
        .quad   0x7283a81dc4f2f3bf, 0x44f0dade332f7907
        .quad   0xa54b4fb8298015a7, 0xcb193a18e76cd14a
        .quad   0xcfcd332d359483ba, 0x14168e6150fcca21
        .quad   0xdf27e1d5457d1a8a, 0x874d161497b4ef7c
        .quad   0x6d42a7de39a38f4f, 0x1cc55fdb069df85a
        .quad   0x149a0e76e0dd5ace, 0x2ec9d5de3b08fc02
        .quad   0x82f08890428bc0dc, 0xce70aa9b6ba76eeb
        .quad   0x0a672144281c11b7, 0x6cb5fd36c9eacbd7
        .quad   0x05fc661b5f97a793, 0x51557c9fedae62e2
        .quad   0x91f72eab6d9cd3c4, 0x99f8178db84d7f46
        .quad   0x7f3a4c4321cc54b6, 0x3ba7dee20c70ecf5
        .quad   0xef04f1e8c3751f3c, 0x3cb33a3488a9407d
        .quad   0x177da68f4d19efa5, 0x436622610557f546
        .quad   0x62ddae208103ae8a, 0xc0722bff836bbec8
        .quad   0xdc0ea8fd2f9e58cd, 0xdfbe7eb50f387f49
        .quad   0xa75c25ecde967bb7, 0xb6344d86faf6c278
        .quad   0xbd92307244bbfcdf, 0x18fc3797417c119d
        .quad   0x68cf6c8bdeabea95, 0x550b216887ab3975
        .quad   0x40b37f30694344e8, 0x1b642f36f06aa59d
        .quad   0x0c98bb651eecc603, 0x2081fa96a66a9ea6
        .quad   0x2d00c45e92a81d04, 0x091e112b4519b6d3
        .quad   0x2c43203f757f5098, 0x8f7ff9e12556996f
        .quad   0x6a2a6eb1c1980c09, 0xcf562bb814df518c
        .quad   0x3bdabcabadcff84c, 0x990ce2f45761ac01
        .quad   0x2f5b8845e4b012f8, 0x70d7ed14c66bff27
        .quad   0x85698d94aa5fa580, 0x671ca325401cf28f
        .quad   0xcfbc07dceceedddd, 0xd801adcba70cb32e
        .quad   0x6199d7f50e09c426, 0x67b6786062847609
        .quad   0xe11465b0b6c75ca8, 0x2418b750034092aa
        .quad   0x0a0362f21fa32cdc, 0x73fa2b4509513b5b
        .quad   0xe4fb5cddac6a1c29, 0x9acfe1cc8c500baa
        .quad   0x93d464b4efeaa58b, 0xc61fb81117a39f7a
        .quad   0x7aa857519e70a8ea, 0x238a79a169efa52d
        .quad   0x466db65bdb59d83c, 0x26ff539c12f8c67d
        .quad   0x66e4172ab872e00f, 0x08782564de4504e4
        .quad   0x3cabf66d95333c5d, 0x3bf0e6914d11b791
        .quad   0x51eb997e4a6dc2e2, 0x0c60526d73c97204
        .quad   0x6ca84d7448d1eb9d, 0x25b0b7c79eeb01ac
        .quad   0xe21fce6c324b3a8f, 0x5a757953cabf82b4
        .quad   0x0229558e058c5a84, 0xe04c589bc8a908b1
        .quad   0xcc3f73a77cd9e002, 0x581be795c3180010
        .quad   0x93ffa403b35f73a6, 0x435f80dbe3c603ce
        .quad   0xd0881cf4c3db3d69, 0x4504a5dfb21d3481
        .quad   0x8ee26a6039175096, 0x96a1c6d2d22704f8
        .quad   0xa9da12e5ec59e610, 0x864fe719581400e1
        .quad   0xe4f59f0a51e70a70, 0xd65b3fec8fd0f227
        .quad   0x1736f4b3f6a25db7, 0xa2631963d6a3807c
        .quad   0x1390c7c528d70796, 0x33af458fdf8216eb
        .quad   0xdc7c59e813dea3cb, 0x61cfdcb99c4dd41b
        .quad   0xc824cdb92401bf44, 0x27df0ac968126af2
        .quad   0xea436eb27dad58dc, 0xc23df5c3d531798b
        .quad   0x214d56ffc998ae50, 0xe948213cf4efc4f3
        .quad   0x2d7dad3ae9a8c52d, 0x5aa16574dcb5701d
        .quad   0xd2ef43fc3e4b149e, 0x76554d3e72cdf4a0
        .quad   0x2a067c39fad8e150, 0xb967eb8e06d48296
        .quad   0x1bcf1371134453df, 0x8b9e773c99bc5741
        .quad   0x133f808542b74382, 0xa94273517fb8489a
        .quad   0x68766f9636575892, 0xfe1a8cfba247a5d5
        .quad   0x020c81c74965471d, 0xccfc51df9afea2d8
        .quad   0x0f7f7cfb33292a23, 0xc107bbd718fbc727
        .quad   0xb99cf7141f8a4098, 0x77aed2e3cf695f03
        .quad   0xf4fe8bbd07c16349, 0x936025e99bd85fca
        .quad   0x8c80edece243318b, 0xd8401b7fd714ec22
        .quad   0xdc4c8b76f6405696, 0x58c1cf29ab14e80a
        .quad   0xefe2d2ebeb301510, 0x33a4448ef2741dc9
        .quad   0xa3fb851cd7960684, 0xa9fe6c0df85445a0
        .quad   0xc0f7413eea197d24, 0x313b7711838ff0ff
        .quad   0xe5e39da99b420928, 0x3a0f766a73adb67a
        .quad   0x51c42eaa928d61c9, 0xd89f569a00362279
        .quad   0xa23089cf2fbee84d, 0xb9012084c309fe0a
        .quad   0xe75ad4d2684c2b61, 0x9df6487db5311e31
        .quad   0xf4d9415b5985dac6, 0x2c5ba4504745247e
        .quad   0x9c5e96a9defcb7a8, 0x54ac1e74994fefb8
        .quad   0xebd008a4a82c3e96, 0x34b01a4d3c8a0c35
        .quad   0xd03c0e929205b77f, 0xdf67e7547a06c8d4
        .quad   0xd80e5737b3d2a932, 0x202c8aa28269052f
        .quad   0x97ee59c8e3da5e16, 0x1a58666326fcd486
        .quad   0xe9eb54de9f6d89b5, 0xd48438ac1232f101
        .quad   0x913e85f1fc9c343b, 0x047b781cf3472373
        .quad   0xdbbd757835f7567b, 0xb910d3e7145ee3e4
        .quad   0x71d50c5aef5f43a9, 0x9e9c94b98eb1adde
        .quad   0xfbfbeb16e40f9405, 0xec2ccc803171bad1
        .quad   0xd74312af84c1d97e, 0x9a974694beb5c2e4
        .quad   0xfe92cae82b492d56, 0xa9fd5cf70e77d8fd
        .quad   0x44c67e8ebaefe8ab, 0xe76abfc6ac4ab8c3
        .quad   0x206d09b017ec9286, 0x68de167db16665ac
        .quad   0xdcfc8cdc30ea4e58, 0xd775325bf063ddc5
        .quad   0x9b48762884171591, 0x6703741ce3f24346
        .quad   0x5cd6353785f0249b, 0xd9c08ee9cf19433b
        .quad   0xb2bc4b142ff40144, 0xe354798f657f275c
        .quad   0x1a1d86ae2cf9064b, 0x13f293d51c057a13
        .quad   0x0549b27e420f2c77, 0x1cd917ee7d6f58bf
        .quad   0x841f9923d0ef9809, 0xd787d344f8ff30c0
        .quad   0x483afc43fa66f43b, 0x12863d7c0bb81dd6
        .quad   0x35bcd674bdbfadd3, 0x36b2af2c82b63d63
        .quad   0x5644ac6fd0849ac1, 0xfd9d7d97cd5c2668
        .quad   0xad0ff9be043e6231, 0x74a3e913ab4aeb91
        .quad   0x11952e75460cf485, 0xd3db146e769f472a
        .quad   0x8d175306f90715df, 0xee5a475d2a4f481c
        .quad   0x247c0a3f81384642, 0xdb2590ccca915107
        .quad   0x72475576eead5213, 0xc68a1cee0954ad8b
        .quad   0x1c0f08fbe407e72f, 0xa6c113259e435bf1
        .quad   0xcf245688c7e36c10, 0x7ed8f5a721ccbd1e
        .quad   0x77c955fdc6170034, 0x1f91bd5a2ba7bf0c
        .quad   0xba6098457cdb8623, 0xdd0f4be217bc5e7d
        .quad   0x8066ebf78946ab91, 0x32f80fda68465455
        .quad   0x1686054f8d952060, 0xea81db8b70678511
        .quad   0xb1af6b43a18d5862, 0x45b60c456b75d2cd
        .quad   0x7a1c0b26eb7b1351, 0xb1cb223f786813d1
        .quad   0x658e3f335bb6cb07, 0x62f812f823cb2023
        .quad   0xb4a535fdc6d8b486, 0x86b4a9971bddda68
        .quad   0xdfb4b6354657eca9, 0x81adabf0c575a707
        .quad   0x5197acf4fc9f57c4, 0x6744b45ea5d2da3a
        .quad   0x52f59d430eb517f4, 0x5f73e4d28c3892e5
        .quad   0x3f6263ebb5cdc062, 0x20d64ff19e07d87d
        .quad   0xf129886964b4af97, 0x592a41514bbfb3e8
        .quad   0x4a5db06e701b23e2, 0x521b4dd001d054f4
        .quad   0x819d3f6df668022d, 0x5f32456c21c368e1
        .quad   0x9154c3f410034520, 0x86d1c2ab3c6b5457
        .quad   0x8a94c8827cac1edf, 0x034718359cd7601e
        .quad   0x3c3db9f686065d27, 0xafcd2db37cae0235
        .quad   0x2591d19386cbf52f, 0x7bbe5fed6a3b2a28
        .quad   0x80c5c67c43c369f5, 0x8d70d484317c6320
        .quad   0x92413e87043c139a, 0xa9a12c0a5daaed28
        .quad   0xd4cbebebc8092b28, 0xc3c90a33340108be
        .quad   0x6dd2faa9404f1ca8, 0x21732ee8cf19df69
        .quad   0x42891470298287df, 0x7871fc750f69a481
        .quad   0xff17686082146c0d, 0x3e55c0ff4b780679
        .quad   0xb0dbf53628291110, 0x45f46a15da6ac53c
        .quad   0xd81c2dd96a245be6, 0x1f22bd664b07fd3c
        .quad   0x2de4a25ab0ba6436, 0xcfc9321150d2bc2e
        .quad   0x66f60795294a1ea9, 0xa9a7b668e55ddf65
        .quad   0xedbde81c9be1c4b8, 0x71382442fc49a039
        .quad   0xa92ec686f88ebf20, 0x70b77a7c4f0f1737
        .quad   0x8b6fbeb80fba645d, 0xa0205f4dec357f39
        .quad   0xb1f61441ffd29491, 0x227ec3f580107850
        .quad   0x6d1c86e1b85c6e32, 0xc3f3f5a755afd6c8
        .quad   0x31bd45775b42b514, 0xd52a108e27e8eba8
        .quad   0x758b55f031427463, 0xabe0d7d4df286e18
        .quad   0x48e1f1def8d3a5e3, 0x91962ae6b8cd3c58
        .quad   0xd94f39b7d09c4e79, 0x62ddd7c4a899e35b
        .quad   0x60cea2f3d13d83ef, 0x0b7b2892302b5169
        .quad   0xc208e1214f316692, 0x45848f02d2dd05b5
        .quad   0xb8fda5e360edac35, 0xbe9bb800afdd4df9
        .quad   0x6d05c5083f78ff9c, 0x859409eb22894dc4
        .quad   0x11efc96d500d8039, 0x4061a3e1db03c324
        .quad   0x64f9bf6f556bc483, 0x7dd73ebc9b312279
        .quad   0xed0ad9fe08a0d85f, 0x03650c54c93ab305
        .quad   0xbd6d3bca3b30dc51, 0x7ccdac8245237adc
        .quad   0xbfe0477c4fe62453, 0xc5d130c865e3f855
        .quad   0xe487fa9c05ca07bb, 0xafb557af56944d7d
        .quad   0xf8e1039a0b81a9ff, 0x466826dcbab8390b
        .quad   0x7748c6d88918d3a3, 0xe9f908a47f551821
        .quad   0x254b1e8903d8957b, 0x9f749bffae1ea17b
        .quad   0x2e3ffb4d520d97b4, 0xaf84522040a5c781
        .quad   0x74b090e9f4a65607, 0x1f72adef6a44c792
        .quad   0x599bb9bce5e46a4f, 0xf6c00294a5c0b40c
        .quad   0x19eb16c59ef68634, 0x81aba494fdd0991c
        .quad   0x006349e71462c875, 0x5f67af6019079255
        .quad   0xe6f0377919bc58b1, 0x84a35f5abee7d36f
        .quad   0x3f47f9a4d2788d50, 0x1b2e618461e65a63
        .quad   0x77d9c0093166ecc0, 0xbe21ca9f707d5bee
        .quad   0x29a8523b3ef80bcf, 0xe5b3274368fb3cd6
        .quad   0x6adbfd10156a026f, 0x50be5b319e986486
        .quad   0x41a30b8fa7557f67, 0xc35d20fde60b12dd
        .quad   0x6e330b5461fb1687, 0x39e2d80a6fbc4e3b
        .quad   0x729949fa49d23a54, 0x55a3e2de04ffcb64
        .quad   0xa6d27c733d1eb787, 0x2c0288c851576803
        .quad   0x078efe9892c25048, 0xfba81bc5e5e70fee
        .quad   0xd22ae43fdce8550e, 0xefff1c62a2b12efa
        .quad   0xe18dda13dfb9ee0f, 0x21a8115b1a9ba4e7
        .quad   0x42ad744062319a82, 0xa064ff9a0c0c8538
        .quad   0x91f6b013606099b0, 0x38bcdbe261110ba4
        .quad   0x60ade439738a9db9, 0x80bf831436a9d4e9
        .quad   0x711553953c17d936, 0x91a01670d9cc76b9
        .quad   0x91a22c9f1f69b7ee, 0x1dbc782b78b6b45c
        .quad   0x01bdd7b279422bb6, 0x2dcb03a9a53f674d
        .quad   0x8e164105e828372d, 0x37f5fc018ba48c5a
        .quad   0xf70461d97460e804, 0x199df0517cdff6b6
        .quad   0xbea397513af9730a, 0x5f41237866699fe3
        .quad   0xc29efdd295e55bf5, 0x9ad51230132cb0e6
        .quad   0x66579685cf432a52, 0x5758e96bb84bab8d
        .quad   0xbca9f19df6214f0e, 0x4df5f4e82dbcfad4
        .quad   0x96fdbebf673547ba, 0xb1f3110aea37ad5a
        .quad   0x437ff4e108b2e8d1, 0x35d33ec5b78cdc01

// Row for block 3: 64 entries, offset 21504
        .quad   0x901bbc5c926e2f90, 0xda88a722fe8ea305
        .quad   0x6fc0bd1ca4538ec8, 0x1eb0bd48f1e9f1ac
        .quad   0xec4c06ee5f01a61f, 0xbe7454d24010f187
        .quad   0x8f2571679e0445f3, 0x57205079ac0a7552
        .quad   0xaef226822454f2cd, 0x9c45c6c7cc882c4a
        .quad   0x7d64b0139deea2b9, 0xcc16e1f8cd8a8832
        .quad   0xbee8b914fb319fac, 0x31519da52956ca8d
        .quad   0x9f10bc348bd94e97, 0xb1e0e37d3458794c
        .quad   0x84af723518ffd9cd, 0x9f80ca9dbe4a9e2f
        .quad   0x63b5a6f387e32df9, 0x4b750ed9ebed0782
        .quad   0x22779da61e0c10fa, 0x70e5263a0d615173
        .quad   0xb7103783892926db, 0x9b783d1cd0b3687f
        .quad   0x6cc5722999622277, 0xa073dbf37499ff53
        .quad   0xfee908a14e4f4dad, 0xe6599f14a15d88b0
        .quad   0xa32f62a09759851b, 0x9bb30eab8902df38
        .quad   0xd10300e973f563c2, 0xbded63ea9351700d
        .quad   0x9d018d82ac21e80b, 0xacf9e6c2964cd828
        .quad   0x89bb4ab91a27c3dc, 0xd2a92d14e7e6d516
        .quad   0x0ea8a095ef3f938b, 0x67bccce5a1fcf0c5
        .quad   0xff050ca21ee6f10b, 0xbd9cb05504b288c5
        .quad   0xfa8fe39e5ebb5d7b, 0xa15a1736781094e8
        .quad   0x6264b7252850ff56, 0xb6d661dd2814957e
        .quad   0xbc38e6a7cec13c8a, 0xa453c3c948bbd92d
        .quad   0x64455534c6ea2b98, 0x4b43648fc4a49c98
        .quad   0x3b645b2499910bfd, 0xd5a6679b754d27a6
        .quad   0xa6133da13751f710, 0x980f6166af2c5049
        .quad   0x537efdfb41a6d251, 0xc1ea9a24b6131d0b
        .quad   0x4f07df9ac45c699e, 0x4af503fc6dd9c5f9
        .quad   0x32348c285c2c924b, 0x3abf303bf9ce74d3
        .quad   0x302868a80b930890, 0x0ca00bec0ed73ac2
        .quad   0xf661dbf826482621, 0x558f8c4616d63979
        .quad   0xf53db1ef8c4cf010, 0x529c2f01dd0fd539
        .quad   0x5b6d1f6c7c9c52f6, 0x925ac836612b80c0
        .quad   0x8cb0267fea960e8f, 0x27308bfb10d3c1f5
        .quad   0xca2d2a7fef69fee9, 0x70d77e95e61521bf
        .quad   0xbd343506f4523312, 0x84b7b5ddad972c78
        .quad   0x186e3266b842f2ea, 0x3f9b63522a995558
        .quad   0x1a806fbc24857a5b, 0xf3ec1ba7b81b46be
        .quad   0xaec206fbc7bb30f2, 0xe74595766a73bd40
        .quad   0x1960a6245835dc9b, 0xf0cdf523f0e32bc5
        .quad   0x9cd699f1a4ef4352, 0x3b33d9c0d44c5d7b
        .quad   0x30cc72e2255c281c, 0x6cc0c09e870cefb7
        .quad   0x10d16d2fe7b4de1f, 0xc6900c09b73ab1ab
        .quad   0x5b2172c717f558eb, 0xe54c661350eecdb2
        .quad   0x8c0e4fa049796542, 0xdd230f7d31b5f51e
        .quad   0x0c3635d6d731f58c, 0x29272427e0df070a
        .quad   0x3c4ad8fc894af39c, 0x4bcc36a04e3903cd
        .quad   0x1a5cc731766a932c, 0x2b074f25cb76b999
        .quad   0xa9fb58519745f852, 0xde2afc793a85c75b
        .quad   0xabf2b8d9b98547c8, 0x26e91b6c47942b0d
        .quad   0xc837ce322907ac87, 0x908a4b534276e93f
        .quad   0x988ec5775a03e27a, 0x63db66e6f11dff38
        .quad   0xba68ca2a0ec071eb, 0x016cfc1207fbb791
        .quad   0xfe8c9a10e947669d, 0x3621be4cde546533
        .quad   0x4b8ce27f46a12de7, 0xfa1ea83c39f5f732
        .quad   0xb118190602c0fda6, 0xeebdf62a38c49f8d
        .quad   0xe2e105451e1a1f64, 0x4e324f3b7ea1be95
        .quad   0x1b896805cdb5e8ee, 0x83b20238bdb684fb
        .quad   0xd7dadff0d61e5486, 0x49f40f0731ecbb8e
        .quad   0xe5652dd5c2e86485, 0x854016018b8b5b74
        .quad   0x70753f371c0d91db, 0xfdac3237243b5599
        .quad   0xf47c432f7f9620b1, 0x303b0c08057d987f
        .quad   0x4f02d03ba6fc7485, 0x89f9587e2c2a0a22
        .quad   0x7d7c416a04697ad4, 0xa4d27e44407260a4
        .quad   0xb2b83d5cdd27ca25, 0xa19b104a85a9d7d8
        .quad   0x37444b335816de4d, 0x301dc3ff117b4148
        .quad   0xca73e1cdf0ad9f78, 0xe55b6daa5af4b0bd
        .quad   0x37e239ec89c04b1b, 0x0ec28fce1ec9d3a4
        .quad   0xb12b5512041c3b0a, 0xaabcfedd64b46f08
        .quad   0x46d278bcdaf1406a, 0x64518758598273c5
        .quad   0x3c34b50c24fafce3, 0x461ccecf0de81340
        .quad   0x2dcd4867b595bd30, 0xbb6545b36b87463d
        .quad   0x1d4bd19ce1086403, 0xfb72b4546fa0dff4
        .quad   0x448209d78a3c5a60, 0xc1ea9f4d088f67f6
        .quad   0xe516ab06080b7f63, 0xfd5c8930262abb8d
        .quad   0xcf7c11d487ac5874, 0x6345ace03e97dae3
        .quad   0xb778afd508607aed, 0x302e83b87d39567c
        .quad   0x1e8b93500e020a70, 0x0e351706737e2c6f
        .quad   0xff6abe20670bf1be, 0x31c23714c840552f
        .quad   0xfcbfbad3ca5660ec, 0xd48eb2b6e2671008
        .quad   0x3cf99f681b7cfb1a, 0x686ac2d2caa5742a
        .quad   0xc7bedd3c44ea0570, 0x2d2040734361b791
        .quad   0x24c16ee48edd7933, 0x480e29a1cfd887b2
        .quad   0x841031dd16702a7f, 0xeea9a1cc25f79871
        .quad   0xf86abe4135061858, 0x69b1134531445e2b
        .quad   0xc29da654dcf7f87a, 0xa50a14de09eb23d4
        .quad   0xa0f8ce9165b183e2, 0xee785ae71df1d905
        .quad   0xcf8c53a65a595f30, 0x1fec70dd1513ac55
        .quad   0x9ce6bef98c4bba4f, 0x60a46a7b665e2d71
        .quad   0x0dfc2092738aa99b, 0x69acd7e6d81b4593
        .quad   0xa3e36fc837677100, 0xaf777da7b1be0563
        .quad   0x3cffc1ccaabaef72, 0x7f9e8adf4ab36f33
        .quad   0x1ecd4cf1d65d895b, 0x39ad6150a5b232e3
        .quad   0x3321c8b9fac84393, 0xe8259475e5265d65
        .quad   0x442df5c655e3cd6c, 0xb3dcaf4623964401
        .quad   0x49c85e2b9da98b79, 0xdf492cdae51dd2b4
        .quad   0x8175034e9cc1ee44, 0x9a3c6ea27b8a51db
        .quad   0x749da2dd22938b56, 0x6ab2c7213195a84b
        .quad   0xc3be66646f425520, 0x06333120c56a0411
        .quad   0x37d70c576a177577, 0x590df0ebbdd19aa9
        .quad   0x687c88c325618d12, 0xec378dc03ce79dab
        .quad   0xb16e4474ab686f33, 0x3ed2174a2ad3013e
        .quad   0x283d3f3596416746, 0xe262e8f6924a88c4
        .quad   0xa463c27d273e1db1, 0x94d74c642886de75
        .quad   0xb87b5b8a17cbbe23, 0x9ce4680fa378cb6e
        .quad   0xb14dafb9059ee951, 0xa682889ec08685f4
        .quad   0xeef3937e00950e44, 0x462adc737187f2e3
        .quad   0xcf6b578ae480248a, 0xbbdbad025515339b
        .quad   0xee62b03416439218, 0xe1271e0c1e8526db
        .quad   0x64b5aa02ae1a54b8, 0x3883c90a1be4d15e
        .quad   0x682c851b789bf86e, 0x6d4cbe7698f68da0
        .quad   0x0762042bcafd1fea, 0x650a74b60377626d
        .quad   0x3e4620711830e85b, 0x342fc159e44df20a
        .quad   0x8f30715357250adc, 0x0761100f228a69ea
        .quad   0x412d8519d378f33e, 0x8396db61310c13c7
        .quad   0x4f849c595355f9f8, 0x679df76d3014028a
        .quad   0xa00f381d6185c732, 0x0fd4a53f17602d29
        .quad   0xd6adebb576a788a2, 0xc9dde08660b5839d
        .quad   0x11db00032d8612d2, 0xd39de2a76f3bfb9d
        .quad   0x6e57ebe88f4f60f7, 0xb22d919c462ad3a4
        .quad   0x7c8e50e3b93229da, 0xdec338bc86ce5613
        .quad   0x39fe924a977c852a, 0x1fefa44bfedcb55a
        .quad   0x77376a89c3b1a29e, 0x05f414355fd3f9b8
        .quad   0x41fee2f9de513f6e, 0x81b0cae93892733f
        .quad   0x940074a912ad51ac, 0x4b9d8e8b55317303
        .quad   0x6a74f0bbcab25f4e, 0x5288d878f85a1f26
        .quad   0xbd78ea90611c3d86, 0x14f0e00ec1e666ec
        .quad   0x401364bb7f9776d5, 0x653af7d062e983a3
        .quad   0xb165d1d407a504f4, 0x807b53fe14572d95
        .quad   0xb460c44f5154cadf, 0xd869235667042e73
        .quad   0x6e43b0b1b47cf497, 0xe71042e22b1835e8
        .quad   0xc15f58cf91fe1fa4, 0x535e105081d76cb5
        .quad   0xbf2c77062b79ae22, 0xb2c61f3c3d3aae0d
        .quad   0x305003f0b8b138af, 0x28df6b09a6a1d900
        .quad   0x0434dc817f2783c9, 0x92c4b263da05c908
        .quad   0xe5fbbd4889228916, 0x87d954baabdcdacb
        .quad   0x9d378d235a4acaf9, 0xa180223481003aeb
        .quad   0x32ce1b46d63f3391, 0x00ed9d6b375e19aa
        .quad   0x9aba2fca47890524, 0x2f094cb91bd2aeb1
        .quad   0x82c0c1fe646bdda5, 0x10f5ce5107ee063b
        .quad   0x0d87f63955f8b056, 0xd23af886c6f05653
        .quad   0x559e8cea91eae5ef, 0x0c3cc0d1fda9ab21
        .quad   0x6f948983928469eb, 0x12e357e7bcdfa053
        .quad   0xd9816be902b62a8c, 0x51ee460ba8899fff
        .quad   0xfbf451fabd2c87d9, 0x39518e9f22393872
        .quad   0x5275182b0c3175c6, 0x22a5e1bec3452959
        .quad   0xc7de6a3e49831e7c, 0x9963e883354502f7
        .quad   0xb04a0973c637776c, 0x21c75cf85ee88481
        .quad   0x0d3b9eeec1aa9209, 0x354e44316a160ad1
        .quad   0xf55ddac3f131d146, 0x5efaa92ab91bf0d4
        .quad   0xc73e45e0437be29b, 0x49c0cc12069917f3
        .quad   0xc406a32179c03dc8, 0x96fb82f905bd8d0f
        .quad   0x8fcc7d388f50cc1e, 0x920c61228ee0f3ab
        .quad   0xb075ac4e516d6cc0, 0x6d3d2c328a4181d7
        .quad   0xa47818f9ac06ef43, 0xe5240878d30bb52d
        .quad   0x5538bb95e406af88, 0x3511dc1e113e762c
        .quad   0x772af5113ece0e51, 0x1ddf2db1d94847f7
        .quad   0x5ff3aa005f67bc91, 0x754938b2b459e9bc
        .quad   0xc179618d8e934e37, 0xb4346bed40c794e2
        .quad   0xf032a2e37568918b, 0xa03a01428786b0ac
        .quad   0x5e742e9deb56e79e, 0x49d006e03fc19594
        .quad   0xed1804a2e2a2def4, 0x1090cb8cd2e1b07e
        .quad   0xe097fc920b3aa499, 0xaf74bf2b216dc74d
        .quad   0xd6309d642abb41fe, 0x34bb9e3896a67ac8
        .quad   0x69039afeae60ecd4, 0x014fc9136d01160f
        .quad   0x545d7066bb3f7371, 0x441d5fe4b240f22c
        .quad   0xbbfaaa0ce1f369a0, 0xe517eccdd5610242
        .quad   0xf49c781389cbb812, 0x65ef02e18ee36f80
        .quad   0x877e219a512f5e27, 0xa995321861c3dea9
        .quad   0x4d99e321ae13f90d, 0xd282dd97cda94477
        .quad   0x5de0c4f78be9aeee, 0x04fd99edfe3b4634
        .quad   0xf6630a688b59bbc0, 0x4bc74e8e20ef7d75
        .quad   0x1eabc51ad2dcdb6c, 0x1ce5d321b0022c23
        .quad   0x3e585d462f195310, 0x81f62689ba243e13
        .quad   0xe723a93b3848e865, 0xf34b311b134e5880
        .quad   0x0778e23cf610fe86, 0xe6cc5aa099699677
        .quad   0x46650e86e279106c, 0x0f947d77fdb1c471
        .quad   0x5530846d03cf53a1, 0x94ce28bc5d56295f
        .quad   0x1bd2e21a67f10580, 0x328dd1f7204ad649
        .quad   0x4a79426215ceda0b, 0x499e1d62e29a2692
        .quad   0x45d1b36959db6bd6, 0xcd1369b571eb1446
        .quad   0x0e520dd6545cd55b, 0x85aaa85a07529cb5
        .quad   0xb30eeac971ce3c42, 0x3e68497928ef3b7e
        .quad   0x0c5b9fbad03377e5, 0xf2010c3ebe1e2ff8
        .quad   0xefebaaeacddcb813, 0x3adffe5bc4108a1c
        .quad   0xb75f23b5191a2381, 0x6762e83cc127259d
        .quad   0x8222bb896206f2f5, 0x0fec2d0f9c743413
        .quad   0x9fad9567fa0875c1, 0x90820b8325d25b27
        .quad   0x566c01ea1e9736c8, 0x10b14d62f15dad28
        .quad   0x5aeaed483f831460, 0x76f9112903e04d2a
        .quad   0xc004330a9e2c78ea, 0xa6e15234186ea688
        .quad   0x394a84ac0101dfd6, 0x8c9f08dc8aaa8218
        .quad   0x1aba278b1b3e0c7d, 0x862545d98f8364c7
        .quad   0xe4d159e37696aec5, 0x25a3eef5782e8669
        .quad   0x9be13fcfc7628823, 0xec123f3e4f2a4e35
        .quad   0x585be4b721457b56, 0xfed40ed790def3f0
        .quad   0x8d0787403ef290f6, 0x39df06263abaeb34
        .quad   0x1a8c52ee92a9b544, 0x473c0abff5d1886e
        .quad   0x140fcff3ee6033d6, 0xda08c2eb7307952c
        .quad   0x61f3dc57f7fec05b, 0x6d0abc1434da7cd8
        .quad   0x8e1de8fe8c8b28d2, 0x53547f0586b9d50c
        .quad   0xea6312facebe3288, 0x3478f4a5d6ce0fb7
        .quad   0x64cef1de9940b67f, 0x2b4dc2b1947cfbc2
        .quad   0x4e1a8ebb2e53a1e4, 0xcc52c7c7e19abdfe
        .quad   0x1268347281c6e34a, 0xb622f2770e2f113c
        .quad   0x01cf1bcae8bd2469, 0x5ddc06a51d5112fa
        .quad   0xdbb7bb95fcdc2a05, 0x314710f29781b194
        .quad   0x570d6ace74265fb5, 0x2f3d927bd25c75c3
        .quad   0x56c995f0e6809943, 0x8f9ef3dfd5e4e31a
        .quad   0x909f1faf99e04bc3, 0x95a07db80ee1542f
        .quad   0xca6e8ea2756b13a6, 0xd7347d11cef381af
        .quad   0xfc6bc3ea1d6a07fc, 0x9bd68e00adfddb98
        .quad   0x66b5ac5d80716ba8, 0x38aae7ad1d31d0fd
        .quad   0x1b43d85ba6bf4acc, 0x90a053af88dd4619
        .quad   0x039503f92c684ec5, 0x6de6ea652b819c0c
        .quad   0x65dfee09e5b616ce, 0x0959486240ca6cac
        .quad   0x5491d97c2a37575a, 0x03c83731d69fb579
        .quad   0x58e085ca4bc8f35f, 0x64d9dbc24f150af6
        .quad   0x31e6e00e00e387a5, 0x0030618b1bdbdec3
        .quad   0xe7c3a5d0135973f0, 0x39bb605a28060203
        .quad   0xffba2bc3b6240cdb, 0x5d58ba7cafff7168
        .quad   0xd746a8379f2d7462, 0xde564aceb060c5d0
        .quad   0x529a99cfd96451bf, 0x8b409caa19167008
        .quad   0x19a6d99db4ec3822, 0xdef7123c0bdae318
        .quad   0x6caa4191178a50d0, 0x256035a616cbdb0c
        .quad   0x7c0cbe6b572d811e, 0x8dec3813364da8ab
        .quad   0xfe32959c1cb7e598, 0xea7b6969727a2cdf
        .quad   0x18cf57bd455ae3ca, 0xde32ed1893a35732
        .quad   0xf1830789cc498f60, 0xc39908f8909e8787
        .quad   0x24967a6883e285a7, 0x796402cf1d2e26f3
        .quad   0x0b2283a5a6559ed8, 0xccb1ee6f12618b1a
        .quad   0xc5730d48d4dc8213, 0x86626764795369fb
        .quad   0x8756b7f3491b6300, 0xc29f4d12ab8eb87c
        .quad   0x384cc82450b1ade8, 0x0bee2c36da8cc266
        .quad   0xe5c2531724fa18be, 0x28da83b2312ae85e
        .quad   0x67ce9fac25025a49, 0x0e5a61e367abe0de
        .quad   0x95cfe2e021a4564b, 0x599d6e7027640088
        .quad   0x170bcd0d9b2d9622, 0xc5aa5622a5515875
        .quad   0x8942d257622f3a8b, 0x038f2f38e69433fb
        .quad   0xbf2e7ba7b72cac01, 0x71ecdf9c10d30301
        .quad   0xea219ba07da87ccb, 0x5c303c98aab6f5a2
        .quad   0xdb2985791fab0206, 0xef9a2c070e4bd5c2
        .quad   0x5af9a5165566aa82, 0x06a4f8bef7200365
        .quad   0xf1e33d6240522d1c, 0x3e6ea72cbf8e8b44
        .quad   0x9b81be2954eda37c, 0xa317177b06437b65
        .quad   0xfd98f09168ff9ae2, 0x373803b66a3edba4
        .quad   0xedea2b8ea5a438f0, 0x455b75d2253d550c
        .quad   0xd869d346e6e5b000, 0xe56d6c8ce17a7eda
        .quad   0x84b55dcda1795e8a, 0x2543bbb4626580ad
        .quad   0x3c3395e69b1f692d, 0xf2e0c9a45f58f749
        .quad   0x7be12153ddf0c63c, 0xbb7bf38bc6376c95
        .quad   0xe676fc239a1e7e88, 0x1707068c939b4c35
        .quad   0xb4e23149d735c1e8, 0xce46380b856d2ed0
        .quad   0xbc967b034e63190d, 0xebaf26c21730c8b9
        .quad   0x67f07caf0a206090, 0xf69716018efc313a
        .quad   0x440c15fabc4fee01, 0x22e16a9683915491
        .quad   0x64ddf70087f2eed0, 0x47324250d215bc5c
        .quad   0xb0d6fd69a74322d1, 0xd106fd832684df7f
        .quad   0x7082309ac296300d, 0x031a122d9a3e721d
        .quad   0x476f6b3f78d7c405, 0xbe94a0d1f6b62eee
        .quad   0x75824bd8dd508929, 0x13afb118fefb852e
        .quad   0x7685ade44165109e, 0xc2923757aa61ab24
        .quad   0x9a8d4b452e3b4129, 0xda280e6a9a87d704
        .quad   0x56cce75819c5c69b, 0xa153a05d99663747
        .quad   0xe31f7925a3399e4f, 0xdeeb3db5a8584845
        .quad   0x26439fdfbfff6610, 0x0891959587e8d003
        .quad   0xf7d28da17b1d5013, 0xff30de5d95e445db
        .quad   0x6a2b1a0bf21a872d, 0x6394cd445bb61cac
        .quad   0x28f768cfe803afd0, 0x975f56a6a8a5ebd2
        .quad   0x70331c7f1b094447, 0xdb3704981e3a7306
        .quad   0xe3b1c7a6b3d17d92, 0x8b1447da7c215420
        .quad   0x75bec544b3816f0b, 0x48f13a7f1df28dc4
        .quad   0xcec56f2e495946c5, 0x4b9ceded6cbd211d
        .quad   0xd860f710d92acc84, 0xed6e7269d2830e0d
        .quad   0x2cb68e0ab98a9973, 0x86f0291d41284c87
        .quad   0x380d7d4a3906e6d5, 0x8d1204dad52b24b5
        .quad   0xf55569164a116326, 0x2dd586baa347ec8c
        .quad   0x1dde3219dd36024e, 0x31c97f9072397d6c
        .quad   0x01c33b46eb08b5c8, 0x6e1c4fd8f6133105
        .quad   0xca491e0bb4723c36, 0x3b8330ed89fa5fa3
        .quad   0xee79d74be2ca3e25, 0x301516018f2a710b
        .quad   0xfce0a81f30c0bb84, 0xf5696ad60eac9a00
        .quad   0x8d1e72164698736b, 0xb73f3a9fad43fffd
        .quad   0xc43bf22f58a050a9, 0x78880b068938de3d
        .quad   0x5ed8cc2f20ebd7b8, 0xb9d05df6c37400e9
        .quad   0x9b1d149b3e14fa13, 0x79333edec414a9d4
        .quad   0xf0191d738124f539, 0x479431f5c4ef2d33
        .quad   0x7777c5c4beceb056, 0x30854b2e8de218a7
        .quad   0x790b5b32738a270b, 0xf01553f406580692
        .quad   0xc37263312303ee0e, 0x58353e59beb41c40
        .quad   0x46e929dca7a87d52, 0xf17f581abfcbf1da
        .quad   0x903c1c19943e45c9, 0xb58f799a08d3666b
        .quad   0xb21b1cca91ee3b32, 0xba26cb15e0f7b9a4
        .quad   0x45e272acbe7ad497, 0xcd22859ab452c82c
        .quad   0x982ccf190b09e30a, 0x71dd325bd1ffba90
        .quad   0xd0fe88031a406198, 0x3661ce5df267a449
        .quad   0x252c99c2d4ab10ce, 0xf14df239273d6eff
        .quad   0x95aa124c773d14ab, 0x862fb34a3d68e412
        .quad   0x92c727c41a6f2c32, 0xad8b5b9e8e7df550
        .quad   0x035d416b33156405, 0xa3825da9545024ad
        .quad   0xd20d40705a916e47, 0x8690dd971682f2e7
        .quad   0x922d872b281fd99d, 0x19a892253d690756
        .quad   0x4769ae706c419909, 0xab7e6967cf2d0340
        .quad   0x3c5d40c6598a4e3f, 0x2b7ab467fd7a4889
        .quad   0x93792a200fbb8693, 0x1aa615191247ca9f
        .quad   0xaae03eee4eddb3e2, 0x121f6cd3a68387d0
        .quad   0x736656b531a40c0b, 0x4446cf3a713c0627
        .quad   0x4802b608ca0f790d, 0xa8535f6dfed22aae
        .quad   0xdc14c97b2b82fa73, 0x33642c47a4d2367b
        .quad   0x9f18722b1c5c7a94, 0x1062eaf390b46ac9
        .quad   0x48df978ae015313f, 0x334d326d021ecab6
        .quad   0xf85dcfac98fc3cef, 0xd341e632be41a82f
        .quad   0xacf04f4381f668d5, 0x600d8e1e68e3640c
        .quad   0x98cbb8ea396cdb52, 0x11bd013a07ca9162
        .quad   0x33fe15012b8579c8, 0xf2af0d48b702d57f
        .quad   0x8a3d872d3f34a53a, 0xf41263ec9667479a
        .quad   0x28fb7f6269c29ced, 0xaa303249d47d8a3c
        .quad   0x6dc8c1315364bf23, 0xac3b25ddd8ef30ff
        .quad   0xc7be6e97a988d75e, 0x8249213a219bedb4
        .quad   0xd51cd3b922fad6d8, 0x5940fea623b786e4
        .quad   0x4cf7e86284545371, 0x7be0a0256572b425
        .quad   0x99dce51b947ec829, 0x6e4bf9a977bbd834
        .quad   0x99e0ce1c574811e9, 0x18706e957256489d
        .quad   0x69ccb50ddcd7e0cb, 0xe0a177d15d6e916f
        .quad   0x38c6cc299ef14512, 0xc9b015a3658ccd57
        .quad   0x5586a7c4dde11647, 0xc6c195ba6d5ebeb3
        .quad   0x5cc7484ce9d4a222, 0x770032d6cbc9bda3
        .quad   0x1a2886d9084c9928, 0xf2522cf406ff05eb
        .quad   0x8e932f5ac2ff40cd, 0xcc8a6a3de2d83b29
        .quad   0xef293c330369bb28, 0x6990b15cbaf71c77
        .quad   0xee770772f66d9b77, 0xba6fb1b8d60dd50f
        .quad   0x7ed83b8c231c385a, 0x82037216af7ed6c7
        .quad   0x4424eeeed884c9cf, 0xcabf1600d2a822c1
        .quad   0x1a22c59083d8a579, 0xafff22a5ad01060b
        .quad   0xe6f1ca8cadc120f5, 0x572d64a3b8ed6d22
        .quad   0x05f16c952db70608, 0x0725dfa814af5ac5
        .quad   0xc8ccc475e7be7312, 0x493c17f34f0cb363
        .quad   0x2720766d312698f2, 0x4945c671babf9140
        .quad   0x4d2a8744f7c801d5, 0xf67d2b062863274b
        .quad   0x738ed3011143f0fb, 0x2d5a1e3ed2e47d8d
        .quad   0xdb95d001f6be7446, 0xb6fc82b86646e1a8
        .quad   0xb5665886fab9af03, 0x6ce3a33fa905a1e7
        .quad   0x1f54ed12e97532fd, 0x7babf037b34b452d
        .quad   0x4d286008deaa79c2, 0x46e8a0cb141e0717
        .quad   0xe6dff00f8b91511e, 0xecf9b83260beb688
        .quad   0x6c335a7f2a6e7aaa, 0x6efea6fdb5f27819
        .quad   0xec565c945dd423f0, 0x122775d4eb948f6b
        .quad   0xee98e6d0cb2668a1, 0x9934ac8efd95f269
        .quad   0xcd55a98cb61e2cd6, 0x56c76bfe3fa0c4f2
        .quad   0xe958cc1dfab51120, 0x554cea353442393d
        .quad   0x4e0d9783414a49dc, 0x5e011c573585327b
        .quad   0x68a3d1d381e9a8cf, 0x167fa1fee1d7032d
        .quad   0x00af51794fa426e3, 0xc34e3bcf26a5683d
        .quad   0x51ccd5bfb6d23f62, 0x1a7440af3d2e2eca
        .quad   0x975fbf8b5a873023, 0xfa72864187bcd599
        .quad   0xaf456ecd49b80a24, 0xfe9764774b5de437
        .quad   0xf7dc571e88a4a264, 0xb71f903c91746503
        .quad   0x1d372c2c4adffa35, 0xff2eafcd40d11fdc
        .quad   0x0ae1ffd39a686130, 0x68598c87e05581d3
        .quad   0xc018941904f62b8b, 0x94bc0f529339add2
        .quad   0x2ce6d770be64578f, 0xa2f6867fa889e3bc
        .quad   0xc373de75d833259e, 0x3f59177b2e56fac9
        .quad   0x848f97089e43ac69, 0xcad3deb9cead8268
        .quad   0x81081ca8219824e5, 0xa2b08e63737bd340
        .quad   0x022635dc8f43bee6, 0xe24b5f10545c080d
        .quad   0xd5e11ba72f407c14, 0x50eaed7e3caadf26
        .quad   0x84549fb885ef6f70, 0x1f9b691f97916b96
        .quad   0xb48d4fcda3053224, 0xbf0be8d74de9f370
        .quad   0x7b1fcac2be579e17, 0x8c4f86b909334194
        .quad   0x596e01e58f18af5e, 0xe2e18501a0619b26
        .quad   0x9270646e7a799068, 0x705ed37a9c51f3ad
        .quad   0xe943f97837311b15, 0x96fcb08d78909e9b
        .quad   0xf35e5abbb2729138, 0xaec79510ea7340cc
        .quad   0x80777e2216149315, 0x54775bcde5fcbbea
        .quad   0x6f45f31c91c7b45d, 0x394edf58be9df314
        .quad   0xbee0f7b639764312, 0xad0c45fec15e5a86
        .quad   0xf6234c44a850de07, 0x299909d2914a4fd8
        .quad   0x573d87cbec114600, 0x5d232148e1bba5c3
        .quad   0xc67ba2ce40a6ea09, 0x2d54538b9e995914
        .quad   0x590ecab0c9df3ba4, 0x4e904c82fb33fcbf
        .quad   0xd03df8fafec39476, 0x7a97c8b62d3222d6
        .quad   0x0a21c9b6417349d7, 0xb9f53ca30f539062
        .quad   0xd364d53d531a8230, 0x7d5801fed73753f5
        .quad   0x468819fb41850ba0, 0x7c9104213660b422

// Row for block 2: 64 entries, offset 27648
        .quad   0x9855efbcab53ccfd, 0x9832eba2f3afb976
        .quad   0xddc8db57a253f62a, 0x41e2bb6df85da1ff
        .quad   0xeff89bb99b324b76, 0x50e4eab9a692e686
        .quad   0xbf2f886653597226, 0xa7d9abf89434d76a
        .quad   0x6f0f6511528ca089, 0xa68f434db1ff6ea6
        .quad   0x1df47081758fa463, 0x74242b9b156ba081
        .quad   0x30c50e3febe49de2, 0x71f8df6e61d875c6
        .quad   0x19586e8fe24c7635, 0x7dd9850be9c86960
        .quad   0x3b736d5dd820a420, 0xc891d916e5fe1018
        .quad   0x7bb28e7b3c8c8378, 0x949558025bbb7deb
        .quad   0x8a5e16d3e4a8a38d, 0x9685e30b23c363dc
        .quad   0x2eff7afb882c2a20, 0x8f1d08fa473c8320
        .quad   0xe725d53e32066b9c, 0xf7cf3d38e84848d7
        .quad   0x5188a06805757e16, 0x0e59c4b77940337a
        .quad   0xfd996def1ee95fea, 0x102fc81f8dab4632
        .quad   0xee97373ab8851afc, 0x79a92f62325c1cab
        .quad   0x3f8a06bc55d6498f, 0x19d6c36d0038a937
        .quad   0x39157c2691f0694c, 0xb44c05e95c72e9af
        .quad   0x802cdc6b9ecec868, 0x52c09180d07c9dc8
        .quad   0x59fe7fd1a97df189, 0x749e3b8cded65ef4
        .quad   0x9940362b856f039b, 0xec9f757914a9e4d5
        .quad   0xf47f0a2e6751814b, 0x8e16ea884610fef0
        .quad   0xc8d39597d0144eaa, 0x971c8999c0f74e30
        .quad   0x9bd8e4aa45516432, 0x1f8b7ef703890e40
        .quad   0xebd122477666e2de, 0xa231fb3119b9a851
        .quad   0xe4a34239a2fc7efe, 0xaf728d9c071e6bcd
        .quad   0xf336e3a9f5cf12d9, 0x6a7cf54f6e367e51
        .quad   0xc7b0de27ec6bccfd, 0x342d33ac36bb3a9c
        .quad   0x4eaa6bcf18f924ff, 0xc2e9ab3a1b322d51
        .quad   0x134bfab14ba0a4a1, 0x278522edc380980c
        .quad   0xbd4c85ab2c4ad308, 0xaa60b8fbc83fd5ca
        .quad   0x051bab9edbfb798d, 0x347494a1fdb3db5b
        .quad   0xca4676691e41e6b3, 0x5edf3a36baacaed4
        .quad   0xe19a0c14446408a0, 0xe24c5d25e02301a4
        .quad   0x2ee5067c1dfc0975, 0xd4d551d92dd125b5
        .quad   0x393f01409023b1b7, 0x024257a8f1b5b8bb
        .quad   0x0ece24bcdd00980a, 0x017218fe2bfcef9e
        .quad   0x847fbc392f3a19d4, 0x97eeb9870af9109e
        .quad   0x176ac7b0c90e14a9, 0x8a67d41d93128858
        .quad   0xbbf35c6043cb3dc5, 0xdaab70de426b0dc0
        .quad   0x469b36a5982c69dd, 0x4647772fae9b9577
        .quad   0x80d28d1a164dac9e, 0x48885a24c2887452
        .quad   0x27870b4762ef4c9a, 0x229227e989b428e0
        .quad   0x51b10119c3fbe938, 0xad3c17599157c386
        .quad   0x5005849ba8a07062, 0x5fdad9e0887ca1a5
        .quad   0xcb6ed536471436a8, 0xed5d736e316c4c9b
        .quad   0xd0095f926da64c20, 0x2af38495825936c0
        .quad   0x76797b8f57703851, 0x09bf0e91462a5fc9
        .quad   0x1c1f69be9e8c124f, 0x50581c6b7f45990b
        .quad   0x90482a83f7146852, 0x67df0c9111752b0c
        .quad   0xa404caeef5e35e55, 0x36f7447d614a391b
        .quad   0xee102287083ef290, 0x57648bbcc6444131
        .quad   0xa59eb68e274fb2b4, 0xa5c1a531d744b9c6
        .quad   0x8fb94020fa1b48a2, 0xd17caecaf2b34b6e
        .quad   0x17cd109343c36fea, 0x99e750d60acc8817
        .quad   0xf0345d56830bc362, 0x3558df96f5caf1fd
        .quad   0x734b840e51e53aa9, 0x541b3fc07295a77a
        .quad   0xe10764c7cbd866f1, 0xcc590f00c571f835
        .quad   0x8b7af5bdc9bf4fe4, 0xaf5533ae403e6fa3
        .quad   0xaaaf26b6af127c1a, 0xb833794243d15414
        .quad   0x3fab840901451fd2, 0x147099f3c6a2c08d
        .quad   0x77e341b691b6a678, 0x30ca8e96789f77d0
        .quad   0x617809d9a232732f, 0x2377f685da5cd1f6
        .quad   0xca6285baa1aa498c, 0xc8328573bea6e33e
        .quad   0xdd330b6bc66586fe, 0x3249a48eb85876c6
        .quad   0x5d9ca62bbaad3b30, 0x55ce684b471ce1b7
        .quad   0xcc51bb6a16164908, 0x29dee89e736a4dc8
        .quad   0xa7f053a0710df640, 0x10ebb490af48ce7e
        .quad   0x3355709a64d38477, 0x4de848fcc386bcdd
        .quad   0x66475f697c26b8ac, 0xa9ed1bce0aa9afc8
        .quad   0xff0f03bed764bce3, 0x64ba62296a8212a4
        .quad   0xe2c97a2726cf48c3, 0xbc44682986d78724
        .quad   0xdca68e4011f0e0b1, 0x00dde27c974d8404
        .quad   0x863043972c647bb0, 0xae8d7359846b82f8
        .quad   0xf3c8a1d09a62e526, 0x51db8608c20a76b5
        .quad   0x032e2bfb79e5d9a7, 0xab04d5cdb2f5bd1b
        .quad   0xe742dfaf2c037d38, 0x00acc164c58917f2
        .quad   0x0af96346c3d1f4dd, 0x1e1bd38f063a3c78
        .quad   0xb2298a0f32e5b1e9, 0x06b6e3b8b5a48a63
        .quad   0xfaec66cb193bfb26, 0x9efe5cac099ab745
        .quad   0x6280b4ea380f6d84, 0xca661edcd54218f2
        .quad   0x7baaf8d08a15e6b6, 0x084c8a5a58fe0472
        .quad   0xaccd4b5c73d220c2, 0x548544864681710e
        .quad   0x6d56756a9946df9e, 0x71e4feaa192377e1
        .quad   0xb98dadac9c5ca77e, 0xb80c98b12d01758c
        .quad   0x7b76f464278f1cff, 0x1cd7db55517995a2
        .quad   0x49052f78e9a51e34, 0x5b9646127cc21144
        .quad   0x2b7490e5feaf277a, 0xb883b9e83db61a30
        .quad   0x3a7c6718ec4a5b8e, 0xf2e340bb77a65248
        .quad   0xcbfd7f9bc59dd8e6, 0xc9690666ac7e5c00
        .quad   0xb1b7be934207c2ef, 0x68e4e69c06b80861
        .quad   0xf24bf9c2b2c611c8, 0xf272448076cc510e
        .quad   0x296156e58e43952c, 0xfac34fec8b5fc78a
        .quad   0x5c0cae642d61496e, 0x87ce89b71ad9d1e4
        .quad   0x2db46934bdc98eb1, 0x8c31ac2c196c9b44
        .quad   0xf1630c1c88eee447, 0x57ce0583ed27712c
        .quad   0x777e86093c7a1e10, 0x9e5bf3780fcc1977
        .quad   0x5214b4c9dfc141f6, 0xe776a7f4f45cad22
        .quad   0x3eece4103fd7a492, 0x07e623eaada17590
        .quad   0xa324432bf906f01d, 0x56f1c36ea4db6bb9
        .quad   0xbc1b47f5b7a7a472, 0x49db92177144d4a2
        .quad   0x2919684c690241cd, 0x6d8ce3b867d91729
        .quad   0x92b3a0ef06b4dc6d, 0x4049942f0e884ef9
        .quad   0x97a05b19100db9b9, 0x92327f539c56486f
        .quad   0x16fa00f740068a1d, 0xdb276ef672b6e7c0
        .quad   0x2696802eb18b9fbf, 0x8fbef91e387c4851
        .quad   0x685d9de003797803, 0x6cf1adf301461ea7
        .quad   0x13601f80daec461f, 0xaf02f3b40e2f8e46
        .quad   0x764b8e19b25a3600, 0x4e5fc003a09039fa
        .quad   0x8b740fc05203feab, 0xb4a615e31301e2f7
        .quad   0xc4d471ce7439f72f, 0xbf40876d450f37a7
        .quad   0xf19b64089c7d12fc, 0xe1041862c63eaa9f
        .quad   0xd21363f0c7e5997c, 0x7c24a37c10466be5
        .quad   0xd7502e722685a498, 0xc29ee5af7fe91e6e
        .quad   0xd78adad4552c1a93, 0x8712e585ee45b046
        .quad   0xe64c6031316aeaac, 0xc393c1c3d49a9224
        .quad   0x17f33d630dc9d991, 0x5839725a046a1929
        .quad   0xea0932504129ad0b, 0xfceffdc3ca1bc3dd
        .quad   0x9b34f3c8bb1619b3, 0xed6f519589925913
        .quad   0x82c64e6ef0d7ca1b, 0x1b23b317b741b02c
        .quad   0x976988fc56986409, 0xe1cf758428d0ae7e
        .quad   0xe9894a9a1d623d5f, 0xe3d551285baa1ca9
        .quad   0x42df8b1d50a3d265, 0x0b276a8174f9d0f5
        .quad   0x01e71c79a8d8609f, 0xa165e35a120c58e1
        .quad   0x9796e88c5135b738, 0xd634aac2f747cc0f
        .quad   0xb076a6d9dc4e1360, 0xa5c0dacc4c2beb51
        .quad   0x8d9273d072fdc88a, 0xb49973afc3bd59a6
        .quad   0x679f28f92fc5adbc, 0x6209ff93f340a977
        .quad   0x5b008d5e1a56aac5, 0x636dd9cad83a0ca0
        .quad   0x46fda1ef356f11d8, 0xeaf4b27611f4c2b9
        .quad   0x0d13d9eaa6336d9b, 0x2f826e652f6ae377
        .quad   0x8355ad517e5c3c6c, 0xd48556ca87a42b3e
        .quad   0x6f5161b2de2b1cbb, 0x6c627d9a27982771
        .quad   0xdc8a72d9bd98564d, 0x77fcf406622a0e7f
        .quad   0x20934631175c6c78, 0xd4549e98e6355c11
        .quad   0xa05a18020c420019, 0x5915f409fd5ecb67
        .quad   0xecc534d75d5b3f7b, 0x095fbf659cb6da71
        .quad   0x839db9c4daf7e371, 0xf218ac9cb7a5ccd4
        .quad   0x278f0c5cf62247c5, 0xe81e451aba4d0c34
        .quad   0x375a646c8ad30a80, 0x8e4095b15502a2d4
        .quad   0x9f9f1f7269fe233b, 0x3d98910263717000
        .quad   0x1659b0141e5dfbf2, 0xba71ba74b6db1f0e
        .quad   0xeabfe99ee320021d, 0x745dbdf00545e264
        .quad   0x58ee723eb9e65660, 0x2553d9f5a5334eb3
        .quad   0x8377bfe02772427f, 0xdb116495fbe70064
        .quad   0x3fb50616e59d572e, 0xfc3528345315dc8e
        .quad   0x766b968535136424, 0x499b9d68cf867a8e
        .quad   0x0851899a8af9bc27, 0xbf1055fa4ea1ae1f
        .quad   0xc3eb2d61828a1a12, 0x4ce62f88e2b37f21
        .quad   0x34b6cfd6649a69e3, 0x8f65888bc13d2034
        .quad   0xedc141c55b579408, 0x8863c695a017d180
        .quad   0x6ba5f56e7da52f73, 0x2617315280756604
        .quad   0x843bacb7d7b25a77, 0x161e49eaca016fe7
        .quad   0x4d717622b79d19d1, 0xd22ddc8a3c6d629a
        .quad   0xfca6f427493b0778, 0xe036ccd5b6900f38
        .quad   0x995dd6c9cb770c38, 0x5629ab5884cd5e02
        .quad   0x0ca0d1995d926aea, 0xe03e4068faab5998
        .quad   0x9f402e8d7446565e, 0x2493dcc1f18f3966
        .quad   0xae811e3dfa02c2da, 0x6df55f99d0735cbf
        .quad   0x49c13f783bb66bf3, 0x72b40bd88bf529e2
        .quad   0xb5ab1241c333dd2d, 0x01771d39da21d972
        .quad   0xb4eef02cfff4b882, 0xa09a4f51dc400ada
        .quad   0xaf779bc1a84f7f6d, 0xdb1a95c8f7752842
        .quad   0xca3d14470b225961, 0x9d33d99ac3ef6568
        .quad   0xf334581547704368, 0x1fd2014d6f17f6d9
        .quad   0x4ace1ebd4308828f, 0x923d2eb11523fbf2
        .quad   0xd96c8506392b2b22, 0xe2c689ed43e78e10
        .quad   0x99646d5011144c76, 0xb9e2bc30ff330b62
        .quad   0xca378805f8ca14dd, 0xad730e921cc67875
        .quad   0x07f09f64335fa68f, 0x54097fea291f9a20
        .quad   0xe8c82d91ef576eec, 0x5b1bd535877edd45
        .quad   0xa475398866ebc815, 0xca67ebb25cf744cb
        .quad   0x58132c7e26f4f2bc, 0x6b62283622456971
        .quad   0x0483ba1abfdd89cc, 0x26f8f6909ae45cec
        .quad   0x57f5f518d757933b, 0xf7f6817b1c7c9974
        .quad   0x1b8f6e9612894fb0, 0xa03092deb5d93e4e
        .quad   0xf475722954fd3a80, 0x344663781b088813
        .quad   0x09ae38000090af71, 0x5c04eeb1fed168c7
        .quad   0x38183dfec17868ab, 0xa60c8ec2304d8f3f
        .quad   0x7a6f36c066e1e2e9, 0xc635c0071985fcc7
        .quad   0x76cbf5c2139134b5, 0x7b81679d035b313a
        .quad   0x68847f19b2d92571, 0x4e608e885b7ca3cc
        .quad   0x3292af7c90ecd9ba, 0x0adb4433c056b022
        .quad   0x5c5ff80c96d3f1f6, 0x7b509b8b9b8a06b0
        .quad   0x5701c89315633a6b, 0xffc10ea5e8397c2e
        .quad   0xb1da12f7e3fccc4d, 0xbea148a8b4f18d5b
        .quad   0xa32e5325d0eb88d7, 0x522b43bd08696d97
        .quad   0x437f3325808957ab, 0xa42a818450a0877c
        .quad   0x678e238298e99ac2, 0xc7ef0e9ffe6936d3
        .quad   0xb8c9c37a8d866bcf, 0x8e99af35da7686f0
        .quad   0xd030ddd24f7cc48c, 0x8af461732a74a0ce
        .quad   0x803cd8644422f267, 0x4d2bbd6ac68fa8b8
        .quad   0xfedc2813c071330b, 0x60f006f379e46b5d
        .quad   0xcc334a3eaabe9f33, 0x190253d95e6fe214
        .quad   0x48ee4718b2ddfd5d, 0xc95f537881a71efe
        .quad   0x87f6356f634144bc, 0x810b0ee02cd991dc
        .quad   0xb31805165cfd0099, 0x6f94f21fe36771d7
        .quad   0x169eb2f77f310564, 0x38db960ed8b7ce80
        .quad   0xd3405947db68a611, 0xbe68776775800355
        .quad   0x5cb3a5d710fb2915, 0xb785a76490c8dd94
        .quad   0x404542010040ed92, 0x188c94414a61d9a2
        .quad   0x59fe1e922a22596d, 0x3c1546d4f322627e
        .quad   0xcdd54e884c58b0f9, 0x4d78f69ad7acf303
        .quad   0xdc25322e67fa44e1, 0x797b87a906cd01d3
        .quad   0xfa6cb5da63466686, 0x74cc8d03a4a0f8d5
        .quad   0xd5accea99dec8b7a, 0xf0e9b8d5d99eee89
        .quad   0x14d9dbec6178a701, 0x76e86154f702967c
        .quad   0x3e198544c457a946, 0xd1de62b4b4e390fd
        .quad   0x2da3dbcad498b935, 0x48cee23c16369244
        .quad   0x7208dd617ebc5d23, 0x880f5c8b5fe18e43
        .quad   0x0ee1bbdcf7c6bbe7, 0x2e115f29f2939034
        .quad   0x4c56f8660691d26d, 0x698634a7fa00f6bf
        .quad   0xba039738edbd79ca, 0x02d2cb475bc6c5ec
        .quad   0x04e4ef981058d27e, 0xeb0eb67d321adfa9
        .quad   0x670ba1ab3e91a787, 0x0fc01aaf9e1f627f
        .quad   0x4bc4ebcc9f6db6b2, 0xcd06a3411db85fcb
        .quad   0x6762565c02e166f8, 0xb31b3c1cfd62ddc1
        .quad   0x435d4b7f68440591, 0x8b5f060b89f3ec73
        .quad   0x650a3dec5668ff07, 0x7de0c818c8107bcc
        .quad   0x2974081f396e41d9, 0x4f1dcb3b94372849
        .quad   0xd33b45da661862e4, 0x0935330b9ecb2af6
        .quad   0x726b460d5683fd57, 0xd058be3780b41c5e
        .quad   0xcc609401f8ed5499, 0xe55f2d6dbfc836aa
        .quad   0x5cc4495c6bbae778, 0xd22a7decf11a0e2e
        .quad   0xb8e1457a2a9ada6b, 0xd4575c4cdb1c0409
        .quad   0x041acc8524615a5b, 0xe17be944bafed3c2
        .quad   0xccb8aa81f0183d20, 0x54f071169b285191
        .quad   0x2db563a228365cb7, 0x67b0b82b7a5bf433
        .quad   0x656325e9cc0f37f1, 0xe85ccf46bb4a813d
        .quad   0x4319ce2463910d34, 0xe88d2a4a257cf6db
        .quad   0x5598fba65d95bde6, 0x6a55341cf5114546
        .quad   0x23469e2c0d839f4e, 0x63705ce7bffa087e
        .quad   0x142d990267abfe01, 0x3692077830446c71
        .quad   0x62fba4db20f3f2ac, 0x17be08397e149c1e
        .quad   0x7dd0efa7f5c2eafb, 0x57fc6bdaec598afa
        .quad   0x2a473e6db811e765, 0x988fa2b60efd983a
        .quad   0xb785fbe37181fb39, 0x8c616c1b58423d4e
        .quad   0xdcad67c73c2efd79, 0x3cf53b349b9f55e9
        .quad   0xb77f0fac68df7d29, 0x28426e42f7edc489
        .quad   0x7a397c3004c00366, 0x9b0f4e5cfc2950a6
        .quad   0x905e466b597eb15f, 0xdb0b8e35b849c912
        .quad   0x07fd7c0973ce333a, 0x3f1550ebbb398b7b
        .quad   0x6805f19e69d1dd73, 0x4f5c86c3086e5d3b
        .quad   0x9056204e64a44067, 0x2df757c5b88abc09
        .quad   0x8972e2d24f02e59f, 0x5fcbb88adfc27b90
        .quad   0xa198d1240a5e391d, 0x0b1afa73812fefb1
        .quad   0xe5aff34ac23baab7, 0xbad41ac1e427d898
        .quad   0x1f855f525bf81fcd, 0x3b9e049299c76228
        .quad   0x3aad6c2ff63dbdc1, 0x5bc09cd2839fd472
        .quad   0x0fd2bfda02702afc, 0xd703940429d6d963
        .quad   0x1e39612a417f9848, 0x173b7ce25bdca294
        .quad   0xd1228a373c39f543, 0x8af91baaa641567d
        .quad   0xaaa25e2e4123f2c6, 0xbb9838bf0369d9b9
        .quad   0x66f0e5809012311f, 0x6f1d25c14172b821
        .quad   0x46213b2b228f8d1a, 0xb28983cf32435411
        .quad   0xf385a05baab38ab3, 0xa52242b074b40655
        .quad   0xd5aa739705a13ef6, 0x0c6e668350cc9146
        .quad   0x8404f1cc163174c9, 0xfd9429f983b7c8e3
        .quad   0xaf9972f7ebfe4e5e, 0x223891544e5944ae
        .quad   0xe0f55bb5305d9d36, 0xbc521aecf3bdc18b
        .quad   0x8e71e7eb5ae70ca7, 0x0ce7b569f1fa4404
        .quad   0xab9c2b477b695f15, 0x5a41a9659bc875c6
        .quad   0xb6cc3461f6550668, 0x8c6c4571dc2c4373
        .quad   0x585dbe947deceb69, 0x8f51f2ae0fb87dae
        .quad   0x44e23941b96f9f22, 0xe1a08386c41dfbd8
        .quad   0x5d29914f461323d2, 0xb1703c5d6e5c0da1
        .quad   0xf1fbb4f4d0e71f61, 0x375d4fa6e58bf0b8
        .quad   0xb858259f4f67ab1d, 0x32483865ea0a43b3
        .quad   0x0a8975a6cdd9a6db, 0x9a81ad0be707bb30
        .quad   0x2ebdbf4951bfc629, 0x128097e7a150c23a
        .quad   0x539e3b8ab7597cc3, 0xc5e7c56c73ac4f16
        .quad   0xdfe76bc9b26064a5, 0xb73c1dd77e4921fd
        .quad   0x43c6175caa004a2d, 0x4f24e991deb5622a
        .quad   0x5c18e077d2f1865b, 0x7a1f5c080c2c9fcb
        .quad   0xc1fdaff13b411ce7, 0x217612679e381d4c
        .quad   0x65b7d3c95e79472d, 0x651f8c7754d7b8a5
        .quad   0xd17e6574deff82a1, 0x330c4c6c39cb2ed0
        .quad   0x6c17ff920a7cf01f, 0x3ec5087d213bb713
        .quad   0x76b3447ade6a8396, 0xae9c5ea1dd9ab721
        .quad   0x5d120b2c4210a90e, 0xebcd55577776ee50
        .quad   0x9c9eb80339a9196c, 0x6627fb6bb8b80621
        .quad   0xdc022e7b1870a892, 0x5dd99f74c515addc
        .quad   0x404f513bd2c69ac0, 0x4c5d352b676b6095
        .quad   0x2e028d12caca56d2, 0x0f8c815e71fc6b69
        .quad   0xee726d2c37de002e, 0xebc6c7196102c846
        .quad   0x56681f3b687a1bb2, 0x912493e93ca8fe43
        .quad   0xd885372688c67a85, 0xf1164923cc1b7ecf
        .quad   0x377e19ea84fb3735, 0xb2942b27c56dda83
        .quad   0xe286d0e45214ddfd, 0x594ddbb47e4a187e
        .quad   0x667f0dc72b791d26, 0x5b2e195ff98aee93
        .quad   0x392a053ab2593615, 0xd8fb4edc374733ce
        .quad   0x2959edbd26adaa05, 0x01dc2ab95e9cb097
        .quad   0xde72c234fa467ab0, 0xf9c8389341c66df0
        .quad   0xc37a2581d1b8ce48, 0x87f7842ec6706cd3
        .quad   0xb4fe65fff9bc693e, 0xb9c3a008e8612bca
        .quad   0x84227ae3b9165c3d, 0xc94beacfb113a6b5
        .quad   0x2366385756142379, 0xeb4aa974a130af5f
        .quad   0xaff73045743f40ae, 0x0b12c204071acf54
        .quad   0xe965e8de24b3a19f, 0x147da7d36cedf112
        .quad   0xb1fb3bf7bddcd8b2, 0x2e06dc4491d10b58
        .quad   0xb23487aca121e889, 0xe7098d5d35106962
        .quad   0xae728706206aa39c, 0x922b188c6ea1ddbb
        .quad   0xc1de2eeebc4766fd, 0xad385beb2a8b28c4
        .quad   0xaf2ae1be13c6bc69, 0xd2dde5e58709b271
        .quad   0xf70097e9d90be2eb, 0x0ad625de659204d4
        .quad   0x5fcadc3888d28ad8, 0x4d0bea491443b199
        .quad   0xcd1d08727d9d9eac, 0x26f225d5a01aa273
        .quad   0x316af78c6ea60c07, 0x924e03c4be8430e9
        .quad   0xbee0b5ba31fb2183, 0x5309675b262afadd
        .quad   0xa080e30698a424d9, 0x946d161a1d1c9825
        .quad   0x2a83443bafa9c72a, 0xed2a8b1bcab3180a
        .quad   0xfb3079148f8b701a, 0x3d3e3f06993d46e9
        .quad   0x35d3d640b83868e1, 0xb9b5c906db09b0cb
        .quad   0xc0782a2a7cfc6ca1, 0xb712083e761a76f3
        .quad   0x233c92a00da1c0fa, 0xe9d94be8fce112c0
        .quad   0xc3404fc7c2aaccb9, 0x2ab9482ac46658a5
        .quad   0x1734a92c8e0f5529, 0xee0e34e309b4fff5
        .quad   0x790c6b608686a4fc, 0x985ae25a31e60eb8
        .quad   0x1b99828f203f862c, 0x496cc9ec6aa96fd1
        .quad   0x328e8b54746f7fd2, 0x2c3c65d3301cc549
        .quad   0x82cb7aa566d5e572, 0xa3a519259c4512d3
        .quad   0x2794a9cbed9ad62c, 0x068c0550a2ed6033
        .quad   0x4e32c624c0b49f4a, 0x666e7cb8eeefcb88
        .quad   0xfc51b7cda222f5ec, 0xf79f4c3c545c8d70
        .quad   0x29c6936647a31ab5, 0x915353631ce50e5c
        .quad   0xdf4734b657885681, 0xda700a0e4cc468a7
        .quad   0x215c03c1294737c8, 0xf86bc8ed9775218f
        .quad   0xc47b8f90c9ad804b, 0x95157f2451237820
        .quad   0x970354866dae1343, 0x0ee771cafb25339e
        .quad   0x251b332ce82d7a29, 0xdda999fe1919261e
        .quad   0x3ef813fb80345dc8, 0xbb0a80be6bd46822
        .quad   0xf91cc42d3c2dba4a, 0x35e2f0a7ec24ae4d
        .quad   0xe5ba769ae15288f7, 0xe57cd4086a43a7a3
        .quad   0x9a362bac4d74628b, 0x4fd0a3e71652e33c
        .quad   0xc6f3fdb58a1c1f79, 0xdf5f694ce9077bf1
        .quad   0xc4bc1c4e6cc23555, 0x69b7c4be6ef8f7eb
        .quad   0x029ed068d81c076a, 0x2fa2cd29ecd211a4
        .quad   0x86a256834a0f9b50, 0x06d5d4afa08b11c5
        .quad   0x097ef385d99a20e6, 0x52711ed654ee77cc
        .quad   0x5988fd283e237f98, 0x28c74fbfbf4281a4
        .quad   0x053f0da195bfbc71, 0x6233807f93563d3d
        .quad   0x27053e028234e09a, 0x69f05bb4ddac8863
        .quad   0x0392375c1e232004, 0xef0eb0838c229daf
        .quad   0x98c13e4eae3e8c61, 0xa5647f0824996a11
        .quad   0xdc48393b518d48ad, 0xea944f1da23630f2
        .quad   0xa34ebfa34ac53219, 0x2faa7d06ff52db14
        .quad   0x100b5873e9e9f5ca, 0x251ce68accbcbff7
        .quad   0xee8f469371d222e6, 0x1e023f5fdb65af3f
        .quad   0x2bd201d6a63a85a4, 0x5f3dedc6b0a629ef
        .quad   0xaa8d04353d143d72, 0x10e2985758b3a7fd
        .quad   0xab4baa4b598d282b, 0xdde00e386c7165e1
        .quad   0xbfa3236c6d34c8a3, 0x1bad1382979c74dc
        .quad   0x693df95a5e2564fa, 0xfdfd7deabaf7dab5
        .quad   0x7301f2366e13c502, 0xd7f5beb856590225
        .quad   0xec9c49fd6b356f68, 0xd41e5a4232e36740
        .quad   0x8f93efe76d4fbb17, 0x505740bb0fa50895
        .quad   0xa6d0971abbe7a892, 0xcee8738584a84e74
        .quad   0x9f1cba92282da2d7, 0xf3feaa3cf37522ac
        .quad   0xed1eb7bee7daa865, 0x5647de8284743b2d
        .quad   0x17aa2897ead145b6, 0xc1fe82ee2b85fda1
        .quad   0xc232a591d2cdad84, 0x667123b92b4eab57
        .quad   0xabf756387770e933, 0xc7c65a537e7db7fd
        .quad   0x32a9bb91590b8ffb, 0xb858a1fdc30b918e
        .quad   0x6cbb5e63e4759f78, 0xcf59947fbd74cd58
        .quad   0x99172b7e6062e4de, 0x64a053b8ca4c29d3
        .quad   0xc258fd016eef121f, 0x6c58da188d990940
        .quad   0x54ab33ddc3aea1f2, 0x20932fa4cb53cf2e
        .quad   0xd9b0c5be4c339040, 0xad86c411bcabd1cc
        .quad   0x5f11ef832c8c026d, 0xe46c38180bcdccfc
        .quad   0x4f8fab3cdbb43eeb, 0x69d07adeeb75b847
        .quad   0x4c9436251340754f, 0x73224221d4dbe7c7
        .quad   0x05fcb1c50e2579c5, 0x86385ebcd4f09223
        .quad   0xe91b5c3217b12add, 0x81e7188f040bd185
        .quad   0x9c2729030b892a2d, 0x18ae17f526d8a252
        .quad   0x57c85020a3a78c8a, 0x99c00f1db704a667
        .quad   0xe088ce84eeb7a35f, 0x35c0f58171dd3e66
        .quad   0x7f57405bc7cefa4a, 0x28e80309e12df99f
        .quad   0x3982ac0d911e5331, 0x7b52f9d2671a7487
        .quad   0x2eff426bfff7a086, 0x38745dc4fe942ee0
        .quad   0x26530cdf9bdb54ca, 0x336336b531d92f9f
        .quad   0x6fc3b0976b3ecb75, 0x427e3b53322fec12
        .quad   0x718b525e5325d656, 0x43c93e5edf64be07
        .quad   0x23cd33ec364d13bb, 0x8f40fc302b05809d
        .quad   0x78b5a3d55985bf9d, 0xb9ebe6e106f65775

// Row for block 1: 64 entries, offset 33792
        .quad   0xa245caf30ef4495c, 0x615bdfcf6e672206
        .quad   0x4e6684ed7d8c7ce5, 0x2f6799b9da57e07f
        .quad   0xa44b0ddb161eee60, 0x6394dbbca258e0cb
        .quad   0x9005207fae43e70a, 0x77d529149b4551f3
        .quad   0x6a2345671eefb866, 0xe566ab3e2e0eca41
        .quad   0xd76ea16c4ef8841c, 0x387d4dbeac21b7ad
        .quad   0x51ca08a041904da5, 0xcc4295c205aca5a3
        .quad   0x94f4d4e6c52b0a9f, 0xdca336867247431d
        .quad   0x8dee5523ada9f2a4, 0x1fbb354c70bd2664
        .quad   0x9054dfc0e4202c72, 0xad8910e42081b2c5
        .quad   0xc5f677ad7739df4a, 0x045e5d09d8ea7eaa
        .quad   0x06ee6a7229547d8c, 0xad15cdd949f8ce2c
        .quad   0x7bf0e382f58d9f40, 0xdd354317d4ae15d5
        .quad   0x2fa9ccf912d568b2, 0x399b7b3a3444279b
        .quad   0x03d2a90f8a22b8e9, 0x72ae30bf0db57dbe
        .quad   0xa70a3827916aab94, 0x4c1f21edb9de45e1
        .quad   0x058ebf4fce75a7eb, 0xdcaee0ffd9f050e3
        .quad   0xe428d64aed7b4227, 0x8c8ca298091c5a4f
        .quad   0xac074757d307ba24, 0xd0344fe20037f4f7
        .quad   0xe4535fdac2662fd7, 0x4ca2d80ae393f346
        .quad   0xb7bdb9140a47930a, 0x0490af77b580a76c
        .quad   0x3a6374d787f44019, 0xbe47ce9882a5b7b5
        .quad   0x05e330290443841e, 0x722650b5eb5c69fd
        .quad   0xad7803ecbc2a5ae6, 0x8330567c6a5c3758
        .quad   0x479b13853c53fb09, 0xadc0bc792694d01c
        .quad   0xa288fcbf5429a56e, 0x145a8f9d81d6a522
        .quad   0x3f9db7f6de4954af, 0x431b2f4bd6ef7909
        .quad   0x398fe7da32a0edb2, 0xeab2a86dbf271e5d
        .quad   0x213e51b3e28bf167, 0x31b051536185b70f
        .quad   0x6b313e97b73b930d, 0x592d0041c985d0c2
        .quad   0x706c5218fe4f6260, 0x9ad6b5debf0f0c2e
        .quad   0xde9ad8fe8541ddf6, 0xe0a2c1741c8e1df4
        .quad   0xe5126f3da9d5f49f, 0xc1b85ebf70ef0efa
        .quad   0xc752f56eefff8f1f, 0x13490d440018c3fa
        .quad   0x4009d43538217314, 0x5af8341c510e3893
        .quad   0x5cb5fdeb8469c65c, 0x95c9561f0aba7c5f
        .quad   0xb0da58c74dc44246, 0x3a33fb868143f000
        .quad   0x9b7c888d6c5e715e, 0xda0825740599e626
        .quad   0x04680a84bd0933ce, 0x2f4a2f3d928bb18e
        .quad   0x555c74a4a17d7dbd, 0x849856d83b6007a4
        .quad   0x8fa636806a45bdfc, 0xa7227e722c2552d8
        .quad   0x6ba2de29d89803a8, 0xeac7b390522bd1ff
        .quad   0x5c49de4dd2335d7e, 0x01245834a5752a4c
        .quad   0xaa6863fc82648059, 0x4d429f10fc4c8082
        .quad   0x92e548548d6e467d, 0xc3acdf695af3597e
        .quad   0x663e247db6ffa385, 0x4d2c3f6fde54bb2a
        .quad   0xc12fc3850754856c, 0x95ee44795725a2bc
        .quad   0xd9802056edd27b3f, 0xe8e401458f1a1710
        .quad   0x3dcc718a61b6bf4b, 0x4754f57307689823
        .quad   0x4a43240931938b97, 0x4e0e5fbfadfeaf9f
        .quad   0xa253f74438cd20aa, 0x3f4d96ba0bb8fd91
        .quad   0xf9e76eb47c93e34b, 0x84db979d23cf2a9b
        .quad   0xa2aa2fceda5252c5, 0x4bc125ffa3c82496
        .quad   0x8b71573118521821, 0x9474596b8bb12757
        .quad   0xa9d8c794d5c3406d, 0xa9e9b0b0bcc41a37
        .quad   0xbd70bec45f49216c, 0xfe7caff4aa5fc596
        .quad   0x54cbfd3ef79cf1d4, 0xd22b3022aac8e68c
        .quad   0x91e5a0765279ff0a, 0xecb61f134ce8b4a5
        .quad   0x9f9cf1f1d772aad0, 0x31f06772a552b397
        .quad   0x85c3e9142bd16aa9, 0x154ad1592b305d8c
        .quad   0xac21fcc6ec1871d6, 0x293259fa4f730483
        .quad   0x35dea1a5d2d5269b, 0x9aeb25e21f1a6f75
        .quad   0x5a959df854b20cb6, 0xd1b666d968153e00
        .quad   0xbd57fabcfc8cf6a6, 0x2c377361b9f798b4
        .quad   0x07bd82a148c30499, 0x5570beb0007b3713
        .quad   0x4a86a34002bc9254, 0x5b0ee60e119078a8
        .quad   0x94cb11d1b8680534, 0x015b783d14c28d22
        .quad   0xc50a46780e90dac5, 0x8cfe7e3e5102c893
        .quad   0x6bd6da4b85423851, 0x7a2b6b45546aca6a
        .quad   0x3611a4923fda03a8, 0x7c3b0ffc2bdea8d7
        .quad   0x39b49013d33c844f, 0x44edbe764f5bd7e8
        .quad   0x0615e42a56d946ac, 0x475436f985bedf4a
        .quad   0xdbec08c3a668da36, 0x705479f65daf5a27
        .quad   0x01d1e2757ac2b321, 0x5b7995ef173489ea
        .quad   0x294cef81f06805a2, 0xcc1040c44cee8cd2
        .quad   0xb00369f7458bbd37, 0x767c025eeaadfb7c
        .quad   0x5e1aa2b85ef485f9, 0x09a4ac26bd1dc4bc
        .quad   0x06383c6f218c0b9b, 0x3299dc119cde4a58
        .quad   0x3c562c0d05643711, 0xffc6bde5e7854fbe
        .quad   0xeb4fa032933bf32d, 0x119968fef4e28f25
        .quad   0x76a442914bdd92b1, 0x7a5f0bc3f2b93d22
        .quad   0x343d903d3435de15, 0xb476759916f6babd
        .quad   0xd8922716efad4edd, 0x4a0ba7d8cfeb355e
        .quad   0x3d77d790218e1178, 0xf173ae7398177401
        .quad   0xc179277fabc8a1ef, 0x00511a524aec44fb
        .quad   0x5df55bbaa5437693, 0x4829a34cbaababfe
        .quad   0x3686f665029ae063, 0x7ee7f5c7ed06191c
        .quad   0xf39ff118b080e9dd, 0xe31f3e6084ae36ad
        .quad   0x1e2255d75098a7ae, 0x7f3fd5c65fb927a8
        .quad   0x00552ef9cb0cc217, 0xfa70e39f5a3a9e75
        .quad   0xa0851c7bd0ff1014, 0x47014ad22ba01be9
        .quad   0xb2bbb15b109066e2, 0x724f678d5b350c75
        .quad   0x59b3283b80381b02, 0x11a22d0f8d0e629e
        .quad   0xb8332fb3298c4987, 0x4295d130040528e1
        .quad   0xd013bd1c0fd8b3c4, 0x29f0135977a6fff0
        .quad   0x603cac7c55bc7564, 0xb08d469876ba6e7a
        .quad   0x462b3d976d679ac3, 0x9065eb34170a0216
        .quad   0xa3e55f96e49b29ed, 0x5584c614eeaa2a99
        .quad   0xabe2c73965bef8ed, 0xb88a34f6198f0590
        .quad   0x2003c9b8acec178d, 0x4c7f72c934567b56
        .quad   0xa79dff25b07b40d8, 0xec7b50139415f5d1
        .quad   0x5532fc67bce765ed, 0x6218d5a9f16868f6
        .quad   0xda14bcfe2dc29f96, 0x377972d32e07549d
        .quad   0xb8a369a891cd3e4d, 0xe34318706f3e203a
        .quad   0x57d278c94d001bbc, 0x6abb5dcff7085b2e
        .quad   0x21844cae840aa02f, 0xeb27214d976d716d
        .quad   0xd7c62fb2a7b5c419, 0x6df24de257a30f2c
        .quad   0x9c6f6c82743ae2cd, 0x6c956da3a809bb93
        .quad   0x7e953f024c905f9e, 0x12e3728001e732d0
        .quad   0x9df9fc169fb79869, 0x2595b2b4b0b91720
        .quad   0x92e67d75fa608a37, 0x73756496f456571a
        .quad   0xaab05861de07a994, 0x3ebedc2dd23435f9
        .quad   0xa0c14d972b742f77, 0xd75c0c8a2615075b
        .quad   0xb6af7b90cddd4cf5, 0xbe34c20da9336cda
        .quad   0xa341135067e0e880, 0x09d47151fae0c13f
        .quad   0xc87ffb8c801ec0a1, 0x9a855a88e6804f57
        .quad   0x01d2cbf28f531565, 0xd50d23168510ef09
        .quad   0xdab82270ecee6026, 0xff192dcef897029f
        .quad   0x08f49ca5e212ab70, 0x4ab49dc85165e5da
        .quad   0x84715d06565165f8, 0x03092675697abb03
        .quad   0x091736f5c55d0725, 0x0dbac680b18f96ff
        .quad   0x62c707c6796e3828, 0xefbe469a81fa8095
        .quad   0x79446e270ff80101, 0xa0ffa680369c6cd2
        .quad   0x5cac4361a4c7c8fc, 0xec359b0b564b2ca9
        .quad   0xccbe7f22569c7d2e, 0x31a7ecf655d00e7e
        .quad   0xf059aefc113f53a8, 0xf71097846ff84ff4
        .quad   0xb96b5505bcf09b78, 0x66e2a7e5d15a78ba
        .quad   0x505d698168595550, 0xa5c57b823011d66e
        .quad   0x9bc1f2af8e858411, 0x308683256349b2be
        .quad   0xbfaa82bd3575fbaa, 0x2edc30fed8610fe5
        .quad   0x83ceb9a37f763b3e, 0x7620357cd234b605
        .quad   0x09ae5c64f01342fb, 0x51d22bbdbedc3935
        .quad   0xc7487db6b70472cf, 0x3a0539f98de62076
        .quad   0x1d47394e34fad664, 0xdf5843f4a4a31eea
        .quad   0xe58f0390a020a470, 0xca4433a446b9e7f5
        .quad   0xc4ab44a07962ad3a, 0x52c1f87c9be126da
        .quad   0xe158546f08d74952, 0xce81cb38c35b9c84
        .quad   0xcd872e0eb5afc5de, 0x71db21fc67a18d2d
        .quad   0x27e4bc5c9bb316de, 0x87664b61b1357d39
        .quad   0x60bfbefc65c620fd, 0x866ab05e20e47a17
        .quad   0xa6360e7d4dff0439, 0x185609f67073ade8
        .quad   0xb8cf66a8b777eb93, 0x15bcf7460d3b090c
        .quad   0x94184b91d4645649, 0xb55f97bd7e9078cd
        .quad   0x3b178647c74d15a2, 0x06e399c1a59690ce
        .quad   0x307b387b17ff7b59, 0x315432b5dac5b958
        .quad   0x47a32f02761a4917, 0x1ea8b6796e12d010
        .quad   0xb247513c47384149, 0xa0291b3b29bb49bf
        .quad   0x30bf822b0abc0a72, 0x354b4a81b4ea5e4d
        .quad   0xae440c69708969b3, 0x6df25ac4f9126ded
        .quad   0x5fb9c2a58fc76ca2, 0xb4662d2c3790dc7d
        .quad   0x5ed55960c50870cb, 0x3819334dc4fa8fbf
        .quad   0x412d2569933d5e99, 0x7d41b1f1a93b78ee
        .quad   0x3c9573d0ef5d3e33, 0x7a25576b9948d746
        .quad   0xbb267d21269ba4ad, 0xa64e7c697531039b
        .quad   0x88cfebd735ed295f, 0xbcc9253b55e98f89
        .quad   0x1f62f8a75c4e68d2, 0xf80aa020bbe9c173
        .quad   0x2f409ff5f4be9c36, 0xd20bc8d1ccd75a6b
        .quad   0x257addefb2b13318, 0xef23d9d79d555a68
        .quad   0xfef54bb0dfb2154f, 0xf341cbe16783d7e4
        .quad   0x5bebcad0cb6c33a6, 0xca6c84dc4d78e2f4
        .quad   0x4a5d677cabbeb00a, 0xaa6be1f8ab93ed47
        .quad   0x6f35347e133ad1a6, 0x2363e25ff350b564
        .quad   0xa40a13335ec7cdde, 0x1b3f05d36d3074f7
        .quad   0xaa68e8313e149d4e, 0x67613d9bd3971b65
        .quad   0x641ce9d47b79eca5, 0xbeedff3de7e8ecd5
        .quad   0xb2ce922ca0360b79, 0xf90565da83ae7c6b
        .quad   0x9efc837910549f06, 0x5e2d150a1fcf118b
        .quad   0x4658ac6adeadcfc6, 0x53ae0507804091db
        .quad   0x641f5d33c496428a, 0x3e0b7add9d57f95e
        .quad   0x44ccaf140097e4c3, 0x2a7d4e1367ff3b8f
        .quad   0xa99541c23dcab9c7, 0xbcf7d7ecbc10f94c
        .quad   0xf7d56b38c2823fe4, 0xa9cbc27ab5e4c94f
        .quad   0xf668521ad3b7bc63, 0x45857134679f2229
        .quad   0x1878cd87ffbf3808, 0x9611f9be7bd73ddc
        .quad   0x586f5c0f4e402c34, 0x786b05e2afa404bd
        .quad   0x0ed25b5be0ee2af5, 0x622568bc3b646d8f
        .quad   0x6249f2fa09f321ae, 0xe8c84a269f1dc5ef
        .quad   0x8d16c6973a1c3139, 0xb2e328068448b652
        .quad   0x5465265bce1b878d, 0x972bbfbfdb3adcab
        .quad   0x5341f19a57d103f8, 0x546968f6b0bbfd8c
        .quad   0xe379cf00a2eab5af, 0xa359a8a79ba1fc3f
        .quad   0xfa49010509fe2aac, 0x7c0c4dad766138b9
        .quad   0x83895fbef53366d3, 0x9c81951ae17bb849
        .quad   0x22b3f39104d439b8, 0x1599c4a9d722625c
        .quad   0x2e1b9b001f4cac2c, 0x0ff84301585e6e43
        .quad   0x3fc03ad6be615767, 0x9873e9aac8d8fd6b
        .quad   0x98d6425c1053c194, 0xf777537a52f0a3af
        .quad   0x9310e0102f70e9ff, 0x1c55688e5d4ec24c
        .quad   0x7afbd534e3dca8a1, 0x89353b23e4f2facf
        .quad   0xed154c5508b67896, 0x2d38f29cf4084b09
        .quad   0xeb462bfdbe982ecf, 0x1b48873941d32838
        .quad   0x9fca00ab407fb824, 0xf24d3597b6e7cac1
        .quad   0x0b0b983f66fc215f, 0xf026b86e34476c19
        .quad   0x923d4dd59a8c69aa, 0x7d306badf8dce5c6
        .quad   0x6abe76139b044bca, 0xf8f730cb0ae50030
        .quad   0x04580c20ab737eda, 0xb25a2afca5c885b6
        .quad   0x9791e351865fba36, 0xd444d6974181b5f0
        .quad   0xed7ea4307bae89fe, 0xadff07ebc5c007b7
        .quad   0x11cd887a35654d31, 0xffaaa2dfe5da3ac1
        .quad   0x49324d1ba24bdd1c, 0x80459b1b05caf7bb
        .quad   0x912894042e107a4d, 0x5395cdd372f4724b
        .quad   0xf914774f0ea56f3f, 0x4ca847ea5a615c0b
        .quad   0x14e39c1a78458657, 0xbccbde2490be1527
        .quad   0xceac8d2c41263156, 0x26dd89e72328e3a2
        .quad   0x197c2636d64018bd, 0xdd65dab732b7f5ec
        .quad   0x12034149db6b519b, 0xed00b0ccf7bc2ccf
        .quad   0x6838223b6779ddd0, 0xada47e4a195e6e5f
        .quad   0x2efcb0929cc0a9ae, 0x08baacee0bf274b9
        .quad   0x263a727d8369e680, 0x8c68916e0ec37851
        .quad   0x66c139a6e38b4eba, 0xb164ec53cba34175
        .quad   0xee291dca40a1bab3, 0x666cc90680e86df8
        .quad   0x9826ad2c1e75e1ca, 0xe4a5a2888cc612cb
        .quad   0xe322e2a7f7433e80, 0x28ac420130e2d186
        .quad   0xe8ae873ab80020f2, 0xa00453a4a197272b
        .quad   0x594c546011a725c9, 0x37b34e3df46ad126
        .quad   0x54b0a04aac764e8f, 0x58672410535747ee
        .quad   0x5dc17a554010045b, 0xe68dca8ec36ff75a
        .quad   0x20a3616bea6776eb, 0x7fb600c0ff2e7238
        .quad   0x7c5c53ba1a332eb4, 0x401d5292c6ec094a
        .quad   0x15cca711859e66ee, 0x0c28ef9db84484ce
        .quad   0x596a9717f3440763, 0x1d1d71679c5407b8
        .quad   0x04702b2c12966428, 0x138cb7279680e3f0
        .quad   0x13e80875ff8737c1, 0xd13911d81e57fdb7
        .quad   0xa28b86447ba28fda, 0xc1d42edd7ea9a37b
        .quad   0xab8db16de9cb4cd3, 0x2429a48dd2ed2f7a
        .quad   0x6fdd35492418e064, 0x4ee6d7f2eeac378b
        .quad   0xe134f8c35a1b5dc9, 0x9006f21abcdf12f7
        .quad   0x0f140e346861a03e, 0x036155ebb5b17368
        .quad   0xa402dc2aa8b7dc47, 0xf4b6b9b5e99026ca
        .quad   0xba693018262aecd0, 0x55dfbc35bcb2f49e
        .quad   0xaa60de4faa229037, 0x0f5421d115f796c9
        .quad   0x3abeb6730296d273, 0xa7763d644aa452c4
        .quad   0x6f663d5f41a7a721, 0x611d00a7abe86688
        .quad   0x13f6a32014dc3bb4, 0x5eb832fdd7918727
        .quad   0x7f071d71ced75eaf, 0xa1ffa1751ae219fe
        .quad   0xb1632540054f979c, 0x18cc4164c06e4f04
        .quad   0x088d80f304ee7435, 0x326829c3a5e9e833
        .quad   0x7c9cfdec34d93a6b, 0xb8401871c59ffd72
        .quad   0xb8891893cce1a992, 0x86a1a743dae444d8
        .quad   0x56d55c8c768a3e89, 0xfd8e48344f125553
        .quad   0x6baa269731f5a19c, 0xd3f06af542bdcbd4
        .quad   0x1c6303885e30ef9c, 0xaf2b1ad7a041ce90
        .quad   0x9a709680ec671f8d, 0xad282e3d9e5f2636
        .quad   0x88ddf063609346c5, 0x25934a92d5f6ffc1
        .quad   0x170e5936138d25bb, 0x6116e1db0e0b853f
        .quad   0xb3082620f353bc79, 0xff346610d3298ab3
        .quad   0x5d181f99c9d816f8, 0x08014a751ac5c04f
        .quad   0x34084a32874c9bf6, 0x8d2933e2012e9517
        .quad   0xe27a22b03facfe76, 0x38de8980da620927
        .quad   0x14e7e314753d11e0, 0xa68c8d71d82dc0fc
        .quad   0xead4a94b3a95f554, 0x9357c8d1b21e4107
        .quad   0x518020581a0dab52, 0x0db6423479541999
        .quad   0x0a122b061625a6ef, 0x88ef46fac822e1a6
        .quad   0x4c7d93039dbeeda2, 0xcf78f7926afd29fe
        .quad   0x00669e03da77e0d7, 0x233a8915540fdde8
        .quad   0x4d756d2c35bfe8ba, 0x7379c0f51995927f
        .quad   0x58fcb6e2886e20d6, 0xd55238cfa5222369
        .quad   0xb15b001c9cfa3c6b, 0xeb8ddb2ba38f423f
        .quad   0x29d17108c6e00070, 0xeb2af0c69027ab08
        .quad   0xaf0df1dafebc8fc0, 0x66910f8c985fb474
        .quad   0xbeea9e2320042818, 0x1bdfdd3dba3dd5a8
        .quad   0x38515275d2367757, 0x3e094cafe02fd6ef
        .quad   0x818a43b03c276f9c, 0x464735f56ed5cc8a
        .quad   0xf4b330fdd1a7b5fb, 0xf3a366b7e0cac315
        .quad   0xf739c189eda37ca1, 0x9f55194eb452d58f
        .quad   0x0aae8412f79df84f, 0xa5d1d044182cf7ce
        .quad   0x2eee28be2ac31b87, 0x37fbd8fe53d368d5
        .quad   0xa92f8f7abf1f59dc, 0x78ccb4965f89a393
        .quad   0xb46f0171b6a318f6, 0x42d9b2ee874975e9
        .quad   0x179bf12cd91fe016, 0x6d9889b83c7bcf71
        .quad   0x9dbca6f16caf6a69, 0x795026efb16cbf36
        .quad   0x04481d6965b09d4a, 0x4c34ca0b3aae4f86
        .quad   0x916fa8930a28e6f5, 0x084955a972968284
        .quad   0x239eddfc939cbe0e, 0x4c9f81aaa56fb4df
        .quad   0xcd890e60fc0719e0, 0x2ae8a37d1658775d
        .quad   0x084d3632de15987d, 0x5e12dee88a9d5ef9
        .quad   0x3798a40b51f50837, 0xb2111e75eb7052bb
        .quad   0x3f78360903f01c04, 0xe42a164e000c5983
        .quad   0x9aae83ebc38e7474, 0xceeb477eb81cc2fb
        .quad   0x63170559ba79c603, 0x95e2f2a4c08a5cff
        .quad   0xd356b4312bf38da3, 0xd0bcd2352fd96c04
        .quad   0xe6a656742ecef341, 0x26aa53be9fa82328
        .quad   0x3c2321e2b449bf56, 0x7966501d06bd41a3
        .quad   0xf9ce9ff6daf27c6b, 0xda858233b775f4b3
        .quad   0x2b634ad43e296655, 0x4c2e62b637e03cd1
        .quad   0x95e483507fb5f5d3, 0x8dd41c93d7049acf
        .quad   0x3d16c4fefb83c8a9, 0x90c8b53d34195714
        .quad   0xdff9084d7ac51b6f, 0xe15aba90019816fb
        .quad   0x9cb53b272f6d6b7c, 0x3cab13b47deec67d
        .quad   0x5cbc8ca420acc165, 0xe6e676d477df2d1c
        .quad   0xc9b810eec4af77b7, 0x72c59b772a47b78b
        .quad   0x691d41b67bf88b76, 0x3dca49b8c9d69805
        .quad   0x73648c76d491c428, 0x15ac7ef88389a114
        .quad   0x134386ad162deabd, 0xa2e5b67934df9e5f
        .quad   0x6016a2c66cfe3fca, 0x5a53606e5f33ef21
        .quad   0x89459b7d88f6b18a, 0x9e08acaade0b9d95
        .quad   0x796edc98b089014f, 0x7ecc41339ee6d89b
        .quad   0xcc72fecb1e530040, 0x7ae0d934f38318e8
        .quad   0xe73c6edf9f5617f8, 0x6fa004511f6b192b
        .quad   0xd379614c9a0b6631, 0xe3f403e889349fae
        .quad   0x70030c1c63dc7b50, 0x93393bf3f6ebc550
        .quad   0x1d9ef9241c77598e, 0x94d23f4259cdbbad
        .quad   0xf35be1849e60af3e, 0x8fbed57725b28dbb
        .quad   0xfa2f4345a88808c0, 0x2e580a9195c9f585
        .quad   0xdb143e9a996642e9, 0x746fc5fb68b7a6e2
        .quad   0xaaffb855f743a835, 0xd01ababda5899c06
        .quad   0x1ab833db36d7f746, 0x4e68de83f9c70d6d
        .quad   0xd4ab51d3e1c04a68, 0x7bdaeb0293f3a44d
        .quad   0x37c3eabadce867be, 0x503ab4943d0f7f9b
        .quad   0x32a041e483310a4e, 0xb4cf7396a19fb765
        .quad   0x37315948d4c49066, 0x02665590fab8fd68
        .quad   0x38e833b3f8a3bafc, 0xbaa28b4d1ff79654
        .quad   0x712240998e4f88a7, 0xae54e84aeec00a51
        .quad   0x382aa3992dbd74e7, 0x87090721af3191d7
        .quad   0x636fea1200ac861b, 0x6bca789091b498a7
        .quad   0x01cbabe337500aba, 0xb7cb453ba7768bf5
        .quad   0x9c16bc3876ce7306, 0x91e2db19d6ec0493
        .quad   0xddf5cf8f792325c1, 0x93386bb3948c8b61
        .quad   0x0156c341191ba144, 0x57382dae258008d4
        .quad   0xfba6f542705225c4, 0x190ed716589a1f0e
        .quad   0xc6abeb47f7b3c78d, 0x442f2856523e84da
        .quad   0xa10335ba6e8c2271, 0x22993df46500dbe8
        .quad   0xb30331986982574e, 0x8e3fc82ef3d5d61c
        .quad   0x989705c807e0a454, 0x09fb6360e8f71af8
        .quad   0xab527001cfb07b1e, 0x7a487e2b224a9a49
        .quad   0xbf71a8c7a1762fce, 0x1ac7c4eea2941467
        .quad   0x403037ff14e2d919, 0x58d04a29dc68ac98
        .quad   0xa495254a6c099885, 0x2e16c09ee0f89554
        .quad   0xe9083e37847cafb7, 0x77cd03ebe79ea399
        .quad   0x2d5256012042713e, 0x9264b1bf34724c10
        .quad   0xc01361f2e6e26394, 0x1981130d574fed2c
        .quad   0xf2e254bf2a73ad25, 0x1bb62c959dde39a7
        .quad   0x1b49cba8cd1805af, 0xe0a506a70dfdc97d
        .quad   0xb989244ecefee3a8, 0xc22769d3c2365597
        .quad   0x218d975f96d668b2, 0x1cb17cafd747864f
        .quad   0x1376ad89657904d2, 0x821be16e4b07c6b3
        .quad   0x06b30e921e064835, 0x24ba273b25462fce
        .quad   0x79884de31b5d2584, 0x293701db01e1b3eb
        .quad   0x61ce9e0f328eab7d, 0x8c5693923171a17f
        .quad   0x3578a55ca430da8c, 0x0f411873c40a5a41
        .quad   0x092ca6238f6ba915, 0x8d09f049fb0e331d
        .quad   0xf35151f77f90595e, 0x4c11d197085d0003
        .quad   0xf2728444c99bc99d, 0x1fd8c00bf2784b8b
        .quad   0xba088186714db331, 0x566c670eada9ea5f
        .quad   0x94f2f53ac2a0c66c, 0x2ba8cdc8fed715f3
        .quad   0x8877f5f274028e57, 0x11215afea88831e3
        .quad   0x56f1994bc4813c6b, 0x38142e94c6032d18
        .quad   0xea2a19e9f16999ba, 0x580cb7f7c6b6763b
        .quad   0x3ee8a4e4306f1253, 0x00c9891407eb157b
        .quad   0x898d461edca4e24e, 0x9e5d7e948a286eb8
        .quad   0x24c99deffb61c0b2, 0xc75d1ccd38375818
        .quad   0x2654887b986f3061, 0xd3a180e798a66e47
        .quad   0x4b2e7383e13c003e, 0x986c0d4052c13f62
        .quad   0x654a1d689dee1a09, 0x128f8a55fedd8a1a
        .quad   0x41376ce847cb78a0, 0x1beeb384f59094b6
        .quad   0x67ae5dc62ffd9940, 0xe507577b8c22949b
        .quad   0xc657fe48cf2c6782, 0x8ba034a76d3795fd
        .quad   0x5546fd3de40505a2, 0x6bff3d22601289f9
        .quad   0x3f9054926a15503b, 0xe07c8b2869a353a3
        .quad   0x72a6ae8bdf19effb, 0x3fef7e0d170dad57
        .quad   0xd4fcf1aa3f3ccd38, 0xbcd1c8c7b9dd55a5
        .quad   0x2bc1ffd0b29ba6c8, 0xf79b2706ea7d9e0a
        .quad   0x8492f3f9ed66bc90, 0x7bda1648c9b92bf1
        .quad   0x696992ad698654cc, 0x1a21e73ff171da8a
        .quad   0x9a8a32e52ac23141, 0xccf685c416bad4fb
        .quad   0x19d4797e616f89b1, 0x0859bd506d81c3c4
        .quad   0x9bce0ea045f597cf, 0x7e16f9cb20d1dfb1
        .quad   0xaeadb1ca33075929, 0x8174166cdf88567f
        .quad   0x9d112307a1372280, 0xfb43bf941653e7a3
        .quad   0x3d0e07bfa38c4562, 0x60fb4581a34c15ea
        .quad   0x3ecde878eea76af9, 0xa06761273a39a2a7
        .quad   0x11dc244bad26137c, 0xf6aa15c009c64263
        .quad   0x5c33ed886c243064, 0x78b24af623655e0f
        .quad   0x76fb7b4eba65d216, 0x80fc25370974e645
        .quad   0x3435e1ff15b17966, 0xc5f26adbaef777cb
        .quad   0x2efcc3314728f5fe, 0xd68c3bd295969626
        .quad   0x8dbf739c788b34d0, 0xe3dbbdf350919f1f
        .quad   0x4b909ae110cc36b2, 0x498307a9c5817154
        .quad   0x26869ccb13a2a71c, 0xeab1544b6d6956b7
        .quad   0x143f4086630d65d5, 0xe10c69d995c75361
        .quad   0x232aead7a100bc74, 0xa0e22f1e025eab19
        .quad   0x363a0b07c00b91e6, 0x609a282304c8f762
        .quad   0xecb1a518923d85a6, 0xa129c55302f98ee0
        .quad   0x0c1c5811bc528710, 0x50c201d09065cc2e

// Row for block 0: 64 entries, offset 39936
        .quad   0xd3bb780315e3d22d, 0xa7bed0dc503062d5
        .quad   0xbb0f3ab8ec214a91, 0x7284024d69e60e87
        .quad   0x75830816bc282fac, 0x6d6d57ae20535fdb
        .quad   0x6bdfdc541d901091, 0xdff6263ab6c72594
        .quad   0xf690aad016906b34, 0x22b752d69e8a751e
        .quad   0xbef2982c96102bd5, 0x52723cdc46d56c55
        .quad   0x4a115106e159b9cd, 0xb30d7819fc16124d
        .quad   0xf073bdd1b4573947, 0x9f37e17b4ff05f9b
        .quad   0xf34da743c9be749f, 0x1836a5b4f9eb995c
        .quad   0xbeb9fd74020ef141, 0x7c01cf021bde028f
        .quad   0xf884d32170a1e660, 0xf3f7db5607a3d8a9
        .quad   0xac0a51f438f436ab, 0xcb8413499bf7882f
        .quad   0x23e6ae833f229083, 0x71be4bbde3c1d811
        .quad   0x338f4f28171dcb19, 0x89eb041859794c90
        .quad   0xdb152d598cfd6e17, 0xa0adb831b114bc3e
        .quad   0x4ed61e5b7d077f81, 0x00273947dea60134
        .quad   0x6547ef71fb049a9e, 0xbf622e850505e460
        .quad   0xf14cfc5359862f96, 0x0fd0f5d947ccbc86
        .quad   0x4743592cc631b4e4, 0x7f1a87199c548112
        .quad   0x8b68fe59755f379d, 0x9bedfe986743161e
        .quad   0xdf30fb1393bc620a, 0x9c1791a24465eb9d
        .quad   0x1d04b2404433e6c7, 0x5b88e15beba7d0ff
        .quad   0x413cf2ea3bbd8691, 0xba3cd21c57d55219
        .quad   0x1d1dba690af07959, 0x42310b1bca65762d
        .quad   0xcd4f86669609bac3, 0xc5a5811f02a13e6f
        .quad   0xe18cf01e203698a7, 0x72ca6d72b6f6c7d1
        .quad   0xbd440cd85a524c24, 0x9ef1d088fb0c7f87
        .quad   0xbefaf4fac824cbb6, 0x68fdca03cb3e276c
        .quad   0x8e2b894b2ee84abc, 0x380699804c67b1ba
        .quad   0xb4ea1e0484e69a46, 0x89604ea159f63cd3
        .quad   0xac27f76231a56d6a, 0xfc786442dcd9b237
        .quad   0xb9d678695b07d9c3, 0xa601ad2010f2bb6b
        .quad   0x6c60cdabd4e7ccc5, 0xe192dda461c1705d
        .quad   0x316a5ffae41ee297, 0x56e8f1f128e8c53d
        .quad   0x70194ca2de876162, 0x50b1da3d9d6357ac
        .quad   0x369a34500cbed992, 0x2d4470e641800cb4
        .quad   0x93a637187a242e4d, 0x80cfbefef09f842d
        .quad   0xbb55715dba4bf71f, 0xf4ed769ff0585aa9
        .quad   0x1025c30f7b4f2a17, 0x1dfd07c2d1cc5a13
        .quad   0x3637103ba7c1d3dc, 0x9f990440a0a68ea3
        .quad   0x79e10650aab71c8d, 0xbf431c6c3555cb1c
        .quad   0xbb9db832f0d0d516, 0x4d52ea8c8a1afa79
        .quad   0x222f3528722015d4, 0x0fa49485e36bdbc7
        .quad   0xb71ffbf239800ada, 0x686883bb44fe49f6
        .quad   0x3a5819a34f087216, 0x57689676f8697059
        .quad   0x0c44b45e0adffa4b, 0x2373db3d895d19e8
        .quad   0x1f7aac2235238614, 0xefc693a58cc8a126
        .quad   0xfadb803b299393f0, 0x983910d952016660
        .quad   0xba1d0b000c701499, 0x1cfbccb2c4fb043d
        .quad   0x322da1d172a834d6, 0xf670209d4fbcf52a
        .quad   0x89d09208cdd9c821, 0x89c48205e84faa04
        .quad   0x9fd983e33c81ccff, 0xb3447b66828fa2a8
        .quad   0xb636a660136bffe4, 0xfd5dda040a8e5397
        .quad   0xf4c624043e905fcd, 0xd628b1ba181f1afd
        .quad   0xcdfc05fb234e317a, 0xcceda59575fa64fd
        .quad   0xc93ed88a4a316671, 0x31152691dbac7f26
        .quad   0xeaaae6f0c2236ae0, 0xf7cd68b4a05ebe38
        .quad   0xff7d6ed5c0fe59cb, 0xbd8244975cebbafc
        .quad   0x066bc38206f5e612, 0x45137c2fe70d6d82
        .quad   0xfde2b053503253f1, 0xba2a4b9c83b0712f
        .quad   0x6440c686e5acb24b, 0xa9195f4ef037d9b9
        .quad   0x59b0732a17b4c88b, 0xce2fa04b65deab4a
        .quad   0xc14e836a37a5b336, 0x68364be650cc984a
        .quad   0x54b1f2bd7e097366, 0xc78ab396eed8495e
        .quad   0x114970fec0cc50cd, 0x9c23d97f1212d8ea
        .quad   0xd54b020759a9b3a6, 0x63f09f8b37c8dfa3
        .quad   0x36323225be95cbbe, 0xc336f1a5d23a0105
        .quad   0xc37e48c94702d73c, 0x817bc5b9aa5b6044
        .quad   0x5504991622a90650, 0x4ef1cb504c04d5d2
        .quad   0x2b50419a40a7ba2e, 0xcf6f3bffadf39881
        .quad   0xcf82d00a28c09b4a, 0xa6f0cae34add081b
        .quad   0x2925e26b92d58852, 0x9aa72685246cf41b
        .quad   0x3ad85728776a5467, 0x9aa98ef5d985612b
        .quad   0x4404df83c4e165a0, 0x7f9e9f23a584312c
        .quad   0xb392e6fbb8852d83, 0xc64ac3ec72a97571
        .quad   0x44f15b4a4152cabc, 0x43bd8b2d7095bf44
        .quad   0x688d8f419409fe4f, 0x7a5e6b572bbed61c
        .quad   0x5f128ba597bd08ea, 0x813806253aa8cd1b
        .quad   0x9133a8e0f680afda, 0xc4f1ea410c8df9c1
        .quad   0x1b588aeb5c08cc1a, 0x4bcba6c2dcec7830
        .quad   0x413b05b439ede787, 0xde634ed1f533e116
        .quad   0x32fe14dbbd331809, 0x2e5123ec3d0b7b9a
        .quad   0x24b305a43ef6dfb1, 0xa63b5883ddea569d
        .quad   0xbd4028257a6773ac, 0x701bb36fe09a5c98
        .quad   0x2cf890c341d5b04f, 0x1e97f2542c2cb0d8
        .quad   0xdfa8caeef0d01a82, 0x9d27ba397aa5d20a
        .quad   0xb349ec5f471f8643, 0x0d2c3d06fcedc510
        .quad   0xf942d08e2db68aa2, 0xb2a22bdee5b9a224
        .quad   0xee97c0ce816f3cb9, 0xd3e154c9609dbacb
        .quad   0x3400baaf33ad1b50, 0x3175c41fb3ea6a9e
        .quad   0x634fbb144f503a6e, 0xe0fc1be71981f786
        .quad   0x3128e8d481da6b8b, 0xe82e3fb306569240
        .quad   0xa59a1745ab0ba6c9, 0x894e77e2e4ab6051
        .quad   0x861254de75cb90d6, 0xde2dbf7080f2dda2
        .quad   0x562d4ad9541975ed, 0xdd25ec619498784f
        .quad   0xbac2823db1e06be0, 0xd9b7602482e90f6a
        .quad   0x2ffeebe1d34220d7, 0x3ec9beb6485bcbb8
        .quad   0xdd9bffa41ca7bf03, 0x97b3fc29f26b28e0
        .quad   0x704568655d6bb991, 0x2c2c17e1d9b77f61
        .quad   0x5ee8577c3eb14de6, 0xa220a1f98ee301fa
        .quad   0xe7905f292667aa24, 0x34e289d6b05026a1
        .quad   0x172717184c25703f, 0xcbc4d92458215983
        .quad   0xcde774fde431098d, 0x9056e8f3cdee5046
        .quad   0xb67e92d33dd92754, 0xe72732d9a114ea28
        .quad   0x232589ad3e635277, 0xd87e374e244af894
        .quad   0x444eca603ed34ba6, 0x925deb3469f6ebc6
        .quad   0x47fb0bb8fd989654, 0x7331f76843e4f296
        .quad   0xa24a1d26f8429dc1, 0x9bdb14a04f845437
        .quad   0x9adbeb76645b9102, 0xa50921ca9c48e193
        .quad   0x30d9e475babc01ef, 0x6b9192fff0366c7f
        .quad   0xe5bf3d4afa934568, 0x63be0791e9ac00f5
        .quad   0xde3c18a0642ac26e, 0x4378343d82791840
        .quad   0x4a4b40e90c035534, 0x61362ba50d0d6c0a
        .quad   0x4e63121a3a31d7d0, 0x65686478b8de8cef
        .quad   0x512cab3de1ca6a6a, 0xa745c1e8cfdc0490
        .quad   0xd77fd5d860e1ce3e, 0x278ffba101bacf7a
        .quad   0x1fd5fedf332cafc6, 0xb02a8d860b82b909
        .quad   0x25be949aab3700a7, 0x7f1b33ac2834d607
        .quad   0x580692b7975d45f4, 0x88d6f5bfa73b0541
        .quad   0xa0d0c957f5cf6c60, 0xae2591cc27eecdd0
        .quad   0x628b77471d898fac, 0x5c0fb5c9a9aec7ba
        .quad   0x322e62ad35221a31, 0x8ba3d4cf790b6ee2
        .quad   0x85a35859798a0a6d, 0xac2cb708c44a7307
        .quad   0xdfbc75da75c24b19, 0xfca4aa7af7d99eaa
        .quad   0xeea1dadb903081fd, 0xddc9bc8d39cb3b9e
        .quad   0xd2739c2d06e1ee7b, 0x9d34959641df19a1
        .quad   0x7479316345d5e86d, 0x6821274b443b2b58
        .quad   0x391283acd841d181, 0x55dd8fcb98bf68a8
        .quad   0x78f9b3c615c92a02, 0xca1e741d6c12b55b
        .quad   0xd7210eaa69f45536, 0xd1e7a24c68b45347
        .quad   0x09aa13ceecfa9bb8, 0xd17dd02c811cab72
        .quad   0x374ac04d6e69b09f, 0x6fe991ed3766d5cf
        .quad   0xf8483fbc3ccd45fc, 0x4832b8a5fcf06d44
        .quad   0xe4772a5aa659c9b7, 0xfc413710ed3c0906
        .quad   0x4cb99d6c52303dbc, 0x11b5c759e5b29a07
        .quad   0x9b7143664f6063a3, 0xfee8d8de207c2280
        .quad   0x161e17c007008153, 0x786fedab551d5ae4
        .quad   0xa67326ea76d64d79, 0xe997f14b9e4252d3
        .quad   0xc07ff574d69732e3, 0x373667fbc69064fa
        .quad   0x2d8822351d26c16c, 0x59efd64131428d05
        .quad   0xbc1090b2e9dc83bc, 0xdc58667f2bc4e400
        .quad   0x179fc8fcff63fd19, 0x0d74566c47acbb42
        .quad   0x6fb115f320867fc0, 0x92ceb111cea0eefb
        .quad   0x0d176079d193cf2f, 0x8e37b230e4b2ac90
        .quad   0xba8121cc6969715a, 0x252a65b0f7a4fb26
        .quad   0x362a093b6ccf7067, 0x4803f35e058a8a03
        .quad   0x1046e4e781a5e023, 0x0fc67e41f8fdc8a6
        .quad   0x9688245ab5ac320c, 0xdf2957ed2e1dbb66
        .quad   0xd30da0589c60908f, 0x5722a4e77fa83b3b
        .quad   0x60d12cbab438b178, 0x95eab1c08c2b989a
        .quad   0x0e369362e5081da7, 0x88c89725388cb6d5
        .quad   0xa8f4115e302bc691, 0xc1a0d7bb26939bfc
        .quad   0x82ced2d4837efa5f, 0x670d91e5ec2a886f
        .quad   0x5fe38495f00a2bfe, 0xae87f03ee95a70e7
        .quad   0xd9d4a75071cfa7d6, 0x7f12e20d0c710704
        .quad   0x2ad5d725b760845a, 0x3f98657670d003c7
        .quad   0x55b20e44f1f6801f, 0x03f2e6af6458e794
        .quad   0x3f4f8aa6232322de, 0x85692b9657a74480
        .quad   0x20ebb02268659dfe, 0x61b882dc1b038fa2
        .quad   0x856f0d03b709894e, 0xfcc86422f98a705d
        .quad   0xb9e9c2fd8e9ffe86, 0x51ddea960a42a8d3
        .quad   0xa744d97b3941141d, 0x6dc272e7da8e7b93
        .quad   0x986627cca7da26f2, 0x2647de0eeea7c144
        .quad   0xf3c6fbb849808d2b, 0x870b5b499c7cd9fb
        .quad   0x18c6037244c929ea, 0x17abff0a292c68ee
        .quad   0x45e9acd66cf2a5a9, 0x7e6ecd9e9c1814c6
        .quad   0x9b01a9004ad9a02e, 0x64d8314db824fbec
        .quad   0x2fb3fa103893c703, 0xaf3790fb477d42de
        .quad   0xfb191d918f45674a, 0xa4538b29ecd599d7
        .quad   0x7dfa1c12fa765937, 0x8ab4a7902948d2d0
        .quad   0x81d593f71c2056ab, 0xc1146c7c96f80261
        .quad   0x0d70159a2510bbde, 0xd1f1db0d9bb034c3
        .quad   0x8b52cbdaa0be4cb1, 0x4bdd6492cfdb5568
        .quad   0x215057be9b55300e, 0xe54e5772192a3282
        .quad   0x7c7b771623072dbf, 0x74d75ddd8f74375e
        .quad   0x26789e07bb542cbd, 0x9d0e37b05b7514fa
        .quad   0x3f520a8f45cca271, 0xd34d1f1241ee9098
        .quad   0x4c3cf715dc97257c, 0x02bce15c485060bc
        .quad   0x54a2dae778463e1d, 0x35625fa4a11c51f3
        .quad   0x210adb0b257ed7be, 0x061f5e7c52e92094
        .quad   0x0ce06262b539c27a, 0xeecb42ad0ebc663c
        .quad   0xe2d6391778676d7d, 0x893b4758d8c45c14
        .quad   0x33899dd2d8a0f07a, 0x623b05d6ba76a468
        .quad   0x22b337923686f658, 0x2c1332060cc072d0
        .quad   0x44af3267f374a590, 0x7d2b1a3dbdc80e11
        .quad   0x9f12db456188dd22, 0x13a007c4e5f0d207
        .quad   0x99882c0f9ae5b510, 0x51e16c38feaf77d1
        .quad   0xc3ecef1abaf35d7d, 0x9397a9823455ed6e
        .quad   0x40cc44a6deb0cebe, 0xcd1cda3ff86b3808
        .quad   0xe30ceecfd33bb8ce, 0x6d031695fbfaf220
        .quad   0xf7a19eb92c0f4158, 0x56a7d6b6fb8cdabf
        .quad   0x08cc24379f1da755, 0x04f338952ebb7f14
        .quad   0x2b45a54d4147946d, 0x9eed00ce854fbcdb
        .quad   0xe6bd11996f1b1d75, 0xf3c961a71db64566
        .quad   0x20a7386671ee4dce, 0xaba7a80b21751ce5
        .quad   0x490b42d4977dc3ac, 0x70e07e487cd783a1
        .quad   0x2291abbdbae5ef96, 0x83b669a8b5b3d633
        .quad   0xf444b314e5885980, 0xdf8f5f03eb31cf2d
        .quad   0x736f8ac642fe74ae, 0xf4181a6f12484c91
        .quad   0x0b21d28359f65957, 0x493348266c68acdb
        .quad   0x84036f1708df0a19, 0x25e7bbc20b6f5e72
        .quad   0x41ab8ff5dd969711, 0x878ffce36a99a847
        .quad   0x23864bd4136dedf5, 0x48c5a1e14342778e
        .quad   0x64225602cd57ae46, 0xb41e3ac2bfce61cd
        .quad   0x2af5b1c01878d356, 0xde9416b0ad6ba5b2
        .quad   0xc98af8900f9d8540, 0x54a5ada4a30ae946
        .quad   0xe08c8fa86a3c5c2d, 0xbc69d276b6cfa296
        .quad   0x839adcafbcc5ed15, 0xfc177761131065cf
        .quad   0xe28c83c87de4e654, 0x495c63fda77c4c6b
        .quad   0xaae11bb5205eecdc, 0xc9c6c303de01944a
        .quad   0x1ea3859d315b9115, 0xf0fc1f1f1163de09
        .quad   0x31a0003e92196a1b, 0x3dcdb9f5b7b9efdb
        .quad   0x7bb80d7d0f6a177d, 0x1cc82e096320f9ef
        .quad   0x70a433a4b4c0aab1, 0x5f4ecb4a3a74befe
        .quad   0x1e24c39e249b1b2b, 0xbca9ab80f982da22
        .quad   0x05abd4b83491d558, 0x6c5c4bbacb7b454d
        .quad   0xb87dd9186f0ef908, 0xc7cc2a1d843a6c89
        .quad   0x405348a3c22fe813, 0xec74d92f2a6d2a27
        .quad   0x64c434d93521341a, 0x9e4bc94143ed5c26
        .quad   0x3acfd7d77af7146f, 0xf6139a5f60b338ec
        .quad   0xa88bd97860e8f120, 0xdef040950373b2db
        .quad   0x43da199f90bf3293, 0x6cdd21eb5e7b4f9a
        .quad   0x7674a12934710b08, 0x486fb31f976c141c
        .quad   0x04a8aa87fa849b41, 0x61df7b430e35d03e
        .quad   0xaf792ec2a2ed261f, 0x8572ed6362667a4b
        .quad   0xa6955e71b3fccb6c, 0xcddead1ca3fd9609
        .quad   0x68e384d0ea6ffe94, 0xc5298720c5a44398
        .quad   0x97bd78ba2fd3c3f8, 0xf88c25f61f5ab378
        .quad   0x22956ef0e13ec7dc, 0x7679ad46b6762837
        .quad   0x6177644aab3723eb, 0xc4cfe69ffdf9fb26
        .quad   0x7bd2bf423379ac35, 0xcf26c02279892182
        .quad   0xc4083edac787f4e9, 0x2706820fce441fd3
        .quad   0x40738aa160d17b96, 0xda98bad633abad1c
        .quad   0x13a6250348127ee4, 0x32d6e70a7eb4a9b2
        .quad   0x0003f1509036a0ef, 0x4c6e0ae26cef8310
        .quad   0xb40524fed9e1d9d3, 0x2f5d893fa6a23fdf
        .quad   0xa15ef3640ce707f0, 0xc17df5955cf90a07
        .quad   0x557baf239251ad9c, 0x5bed014ec72df4f3
        .quad   0x5f30b8d04ee66adc, 0x975a22f28361062a
        .quad   0x59c0dab20f53ec27, 0xdf73aa09b8f87b33
        .quad   0xc6035d38a0b3a528, 0x1bfbd733ebe01dc8
        .quad   0x2b5eb688194ae4cd, 0xe5d7fb7bb287ca20
        .quad   0x7393fa3412ecf790, 0xa823b2c63a024757
        .quad   0xc13e88027eb153ae, 0x5dfcdd4dc8a7660e
        .quad   0xf676dc3cb61a1d1e, 0x456b5ae292007016
        .quad   0xc8dfb0e61df14fc3, 0xf6a13c13d5b1c615
        .quad   0xdf28f9dcbeaf520f, 0x7bd01d6e7f87a1fe
        .quad   0x82bddfc101a7a6b5, 0x9f55ab510d423874
        .quad   0x06dbab374c28a6fe, 0x5347ec8b21e948d7
        .quad   0x15736cfc04450a4c, 0x68cfa3d3bddf4433
        .quad   0xae41583d081a0afe, 0xdd89f7e25006adf7
        .quad   0x2c90b7281697b452, 0xe1bc82255ff1a529
        .quad   0x0d685aa4265909c1, 0x23a25c48819eb3b0
        .quad   0x7f31001db2ca1a78, 0x85ba0ddc1ba21cca
        .quad   0x19260d20a1c6c524, 0x3b5de0945f64efad
        .quad   0xc2cc9577bc12906b, 0x4b05a5a580f595da
        .quad   0xea5f9e3cc22db5ec, 0xaea6fed328b14a77
        .quad   0x16593732e3a86b6a, 0x3cf95d6a6af13b2a
        .quad   0xe39ea23851b785f3, 0xc4c3f8b07e5be25d
        .quad   0x70181df680bdb20e, 0x38a18ba8024707b8
        .quad   0xe86f56ea92f4bd62, 0xc0325ab4c7cffe6c
        .quad   0x7b8872bf342416e0, 0x3d50d32b1ecb0474
        .quad   0xa843f9d4b5e6feeb, 0x43050e030425f3b7
        .quad   0xb86f9448b29073b5, 0xd455208ee2ab1049
        .quad   0xaee9328e90cb13fd, 0xd8047cc0e1341cc5
        .quad   0xf4879d00dbd63a18, 0x9c405b5caf178f3a
        .quad   0xa4cf79343cdc591d, 0x0e583f5bde8fa309
        .quad   0xca4f5f2e9693f763, 0xe6fecf7a1b8dba1a
        .quad   0x6464f8ab501af110, 0x04751ca78ece559d
        .quad   0x206a69c5bcf0925a, 0x8a0e5c9654f4b094
        .quad   0x6a703e7324214b5d, 0x5b2abc7f10f4ad8e
        .quad   0x3341f63b23150dd3, 0x73cbf3d4761cb62e
        .quad   0x39ac9992f8c563e7, 0xaf81baebe59141b8
        .quad   0x3a0d91dbfb3865cf, 0x55c58b92cdec518e
        .quad   0x85a370d1b948478b, 0x8335862447e44431
        .quad   0x548b2994d1b284fe, 0xa4e5c5b39a4e6485
        .quad   0x11f78b4dcc3f2036, 0x22cf71bdcfae7d25
        .quad   0x1b7377cae1c33ef6, 0xd6e134cf0b384686
        .quad   0x535bcb70fba4ca91, 0xc831eca19344257a
        .quad   0xb3b4870a6f92b75b, 0x3286e385bfe26d41
        .quad   0x533137648837e6ff, 0xd72609bd14cc6f88
        .quad   0xfab9d456944b9f96, 0xeda6cf7a0db4b8e2
        .quad   0x5b500a3c43a71bf5, 0xbe0196e9b62938b0
        .quad   0xa1330473df97d355, 0x8f92c868ddaa9ac9
        .quad   0x51aaa01754496834, 0x5e01d9ec5f8f8adb
        .quad   0x3e62840ea6f531ff, 0x1a20993d60701fe6
        .quad   0x3fd621d3a72ec4ff, 0x870356d7f95e5328
        .quad   0x1441de235bbfd0a1, 0x2ab231fb379b8b52
        .quad   0x73321a3577113304, 0x0b3585024dca5beb
        .quad   0xe155de6e867ac830, 0xd9376a87498f471c
        .quad   0x786694e0c8e047c2, 0x468490c0448c85c1
        .quad   0x93b5a3496035be8e, 0xda896eb7831e8e69
        .quad   0xcce7a9b74fb41c67, 0x57403824c6407f8c
        .quad   0xfbd838e399a8e866, 0x68294054ba7ccddd
        .quad   0x5c2d5728a4c1772c, 0x57c82ac8f3450f37
        .quad   0xb446a11cd5765955, 0x04d26c0ee8987f7f
        .quad   0xb746e993ace2abfa, 0x9e39c4bb19bfd5de
        .quad   0xaa8ffd1d175a482b, 0x3cc62b4d1048c143
        .quad   0x03dc9dbc4c2726fa, 0x033848369c18744f
        .quad   0x540b75285fa7bd30, 0x8a6f81b8627b8327
        .quad   0xc6a56b836c41df24, 0x53a2206a49ccad5f
        .quad   0x8abe4a141bbe7785, 0xcb2cb5a25b737a23
        .quad   0xf2e7ddb636dcedd5, 0xea0ef9bae83493b4
        .quad   0xb38dede936c4acf0, 0xb277554dada2eb5e
        .quad   0x465282630d343260, 0xd7c91ba7c735d19a
        .quad   0x466a64e80b0a47f9, 0x337cc7360302ba2e
        .quad   0x76ee120786266f54, 0x21a05a80e4383fe4
        .quad   0xe5a677b9614ee4ef, 0x7f7e43c35050d39d
        .quad   0x6042e4b985105c0b, 0xe427356553377f8d
        .quad   0x4c5617fa8c75bf6f, 0xd841056032027be6
        .quad   0x8e95c8232ddea799, 0x0a2bdd13ff3a151b
        .quad   0x8ca3ed601ffeb434, 0xe8ba7ad9b747614b
        .quad   0x3ba40d3d8db70ed6, 0xf099d4609fc4a730
        .quad   0xd8d1926a0a22f98e, 0x734fcb23d3246df3
        .quad   0x1c7eb0f513d8a114, 0x723d48657a2c85e5
        .quad   0xa9dd0e57fa3afedc, 0x694b94522ea9d3c1
        .quad   0x00a97454d39ebc42, 0x0dde38c715e2f3e1
        .quad   0xec5bdcf09988e5d3, 0x4902130d984a2290
        .quad   0x0794461a759c3362, 0x1f2fd11eb0371869
        .quad   0xf622413512502132, 0x5b1fed5f104a5a7a
        .quad   0x14cf54583d2c1ce9, 0xeafa7bb76771458a
        .quad   0x100621fe4628e4be, 0x80e01a788b136488
        .quad   0x65deda8ca1fe20cf, 0x25016721b96c069b
        .quad   0xa5b85872a2df77b2, 0xb32105440f5d05eb
        .quad   0x0e07f3faa6e271af, 0x0a11e690d5220dd9
        .quad   0xa82718eeb9aeddba, 0x85299d11a1b0509e
        .quad   0xf651829b86bde62c, 0xa5ea04772ba2e4aa
        .quad   0x6dd0ef6fdbb7432b, 0xd4a3726524ead26d
        .quad   0x14db6dc54e8e3358, 0xe7ca544c73e121e5
        .quad   0xc528ca7ee34f40d2, 0xfe611c5d18523288
        .quad   0x7c8ebbe26de02e14, 0x57aef678b5832ea0
        .quad   0x8a209583013d9746, 0x188e0faefe654bc2
        .quad   0x34a29382a5df7ec9, 0x0ec6d0fc5f57e3bc
        .quad   0xbaa69b787feb0d0f, 0xef71e0096fe79df3
        .quad   0x1cab2260289fb901, 0x1b9b49b2605d436d
        .quad   0x0a6612bc653ab8f0, 0xfc11c864fc934fdf
        .quad   0xee9d6dfc23a54121, 0xf97699000b9b20b9
        .quad   0x896bad4507c9b61f, 0x65bd0dac2245e4b9
        .quad   0x8001e34bca44cc78, 0x5a08a0c3ec2bb6c3
        .quad   0xa04ca7ad6b5b8dd8, 0x270e37963c956386
        .quad   0x600a85a41bacffb3, 0xfae056329344a251
        .quad   0x4ae3838f52dd2041, 0x0201a69c326ab43e
        .quad   0x4cd3d4755ae4c17d, 0x474f9a352ca660cc
        .quad   0x5f1d30e284b55184, 0x09b1718e1483c609
        .quad   0x9d2c25823bd2deaa, 0xe72d2e3f1f2ba870
        .quad   0xa6031a32b46e26e5, 0xe36d3f827f08f2c8
        .quad   0xbd16a7f5b6feebc6, 0xfb0862e5dce6ea1c
        .quad   0x934c486733aa48fb, 0xfcb62ffd952056ad
        .quad   0x27dd50068869ce39, 0x93ca2dff82d9e74c
        .quad   0x419886f829072372, 0x64e1b840fd537a87
        .quad   0xe63285c30423bcad, 0x9fa078b92d55eed3
        .quad   0x3da00237a61d4914, 0xaf6ff6f4f4e2667f
        .quad   0x601fe9625b62e4c6, 0xbd5cbead1ceeef09
        .quad   0xb4bc200d06ca11d5, 0x8719053b9bf9efc7
        .quad   0x5f754e515a5289a9, 0xfd671740e446ba35
        .quad   0x355630c19eeb802f, 0x53bf8262dc608601
        .quad   0xc5d2569a29e17149, 0xe6c5e1ab5289eca0
        .quad   0x01bf294c2006606d, 0xf3e9c1af78e193d7
        .quad   0xa303a8672846d64d, 0xfe5720d46f5a6806
        .quad   0xc51cf9e4265a93a8, 0x2a71238848a6748b
        .quad   0x879f167f3b144309, 0x5e42b1d1803ffa72
        .quad   0x69e87b6211637697, 0xc893f7a84e3666c0
        .quad   0xf06845755d216338, 0x4fb0ddf1d3a531b5
        .quad   0x52fa4a72659cad58, 0x99047d9d9180524e
        .quad   0x814b40c61ca8376f, 0x460e63f696a4dcc2
        .quad   0xa49b66ef59235d7f, 0xefcdf51b7a011f11
        .quad   0x66c4d79026d25cb7, 0xc42cb8e45fe3163c
        .quad   0xcb54100f4502fa13, 0xfa7605225a459cc9
        .quad   0xaacb3d28e493949d, 0x131e39a48ee9a14a
        .quad   0xc2fdd38a7b032cbd, 0x5ad27087d33b8887
        .quad   0x551e11f269795423, 0xf5a558640aadb5ce
        .quad   0xcf7904f2e91414aa, 0x6cba4d8ed63f30b3
        .quad   0x3262fbb94b923123, 0xbff3f14742ea1573
        .quad   0x7fe3c13419411ee0, 0xc5f7b721825ca2e7
        .quad   0xa2cca5dc97c6ae94, 0x23aaf3efb6424ce4
        .quad   0x6abef244e6bde2db, 0xd0796f15cc693919
        .quad   0x1f24690440d790da, 0x036218cf7f640d85
        .quad   0x5632899d4fb4538c, 0xa8cdb8623b5cdef5
        .quad   0x52b0eeab7ec11abb, 0xd46931ee7a2d45f5
        .quad   0x0e42521660ca0fcb, 0xe1a6ca91e64d4fc5
        .quad   0xaab6922eceede4bd, 0x922cb01f87c2f240
        .quad   0x58c66683f68ba73d, 0x642501148431e050
        .quad   0x65e134e363ed0aa8, 0x3de29e2900636122
        .quad   0xfa22434fa52f8215, 0x3d81d90a49af766f

// -G = (G_x, p_384 - G_y), offset 46080
        .quad   0x3a545e3872760ab7, 0x5502f25dbf55296c
        .quad   0x59f741e082542a38, 0x6e1d3b628ba79b98
        .quad   0x8eb1c71ef320ad74, 0xaa87ca22be8b0537
        .quad   0x85bce2846f15f1a0, 0xf59f4e30e2817e62
        .quad   0x1625ceec4a0f473e, 0x070be242d765eb83
        .quad   0xa26167406d6d23d6, 0xc9e821b569d9d390
