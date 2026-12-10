// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Square modulo p_384, z := (x^2) mod p_384
// Input x[6]; output z[6]
//
//    extern void bignum_sqr_p384(uint64_t z[static 6],
//                                const uint64_t x[static 6]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p384)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_sqr_p384):
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,64)
        CFI_STACKSAVE2(x21,x22,16)
        CFI_STACKSAVE2(x23,x24,32)
        CFI_STACKSAVE2(x25,x26,48)

// Main computation
//
// This version is aimed at cores like Neoverse N1 where the scalar multiplier
// is relatively slow, so the 12-word square uses one level of Karatsuba on
// 3-word halves. Writing x = 2^192 * xh + xl,
//
//   x^2 = L + 2^192 * (L + H - D) + 2^384 * H
//
// where L = xl^2, H = xh^2 and D = (xl - xh)^2 = |xl - xh|^2. Each of these
// 3-word squares is formed from its three cross products, doubled, plus its
// three diagonal squares. This needs 36 multiplier instructions (mul and
// umulh) in all rather than the 42 of a 6-word squaring.
//
// The product 2^384 * h + l is then reduced using the special form of p_384.
// Since p_384 = 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, we have
// 2^384 == c (mod p_384), and h * c = h + 2^128 * h + 2^64 * s - s, where
// s = 2^32 * h is a 7-word value formed with shifts. The first fold computes
// l + h * c < 2^513 using four carry chains. The part g of this above 2^384
// is at most c, and the second fold adds g * c, formed in the same way, to
// the low 384 bits, giving r < 2^384 + 2^259 < 2 * p_384. To shorten the
// final dependency chain, r + c = r - p_384 + 2^384 is formed alongside r,
// and its carry out shows whether r >= p_384, selecting r or r - p_384 as
// the fully reduced result. This works for any inputs < 2^384, whether or
// not they are reduced mod p_384.
//
// The instructions appear in the natural order of this description, and the
// register allocation is arbitrary.

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x1, x7, [x1, #32]
        subs    x8, x3, x6
        sbcs    x9, x4, x1
        sbcs    x10, x5, x7
        csetm   x11, cc
        eor     x8, x8, x11
        eor     x9, x9, x11
        eor     x10, x10, x11
        subs    x8, x8, x11
        sbcs    x9, x9, x11
        sbc     x10, x10, x11
        mul     x11, x3, x4
        umulh   x12, x3, x4
        mul     x13, x3, x5
        umulh   x14, x3, x5
        mul     x15, x4, x5
        umulh   x16, x4, x5
        adds    x12, x12, x13
        adcs    x13, x14, x15
        adc     x14, x16, xzr
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adcs    x13, x13, x13
        adcs    x14, x14, x14
        adc     x15, xzr, xzr
        mul     x16, x3, x3
        umulh   x3, x3, x3
        mul     x17, x4, x4
        umulh   x4, x4, x4
        mul     x19, x5, x5
        umulh   x5, x5, x5
        adds    x3, x11, x3
        adcs    x11, x12, x17
        adcs    x4, x13, x4
        adcs    x12, x14, x19
        adc     x5, x15, x5
        adds    x13, x16, x4
        adcs    x14, x3, x12
        adcs    x15, x11, x5
        adcs    x4, x4, xzr
        adcs    x12, x12, xzr
        adcs    x5, x5, xzr
        adc     x17, xzr, xzr
        mul     x19, x6, x1
        umulh   x20, x6, x1
        mul     x21, x6, x7
        umulh   x22, x6, x7
        mul     x23, x1, x7
        umulh   x24, x1, x7
        adds    x20, x20, x21
        adcs    x21, x22, x23
        adc     x22, x24, xzr
        adds    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adcs    x22, x22, x22
        adc     x23, xzr, xzr
        mul     x24, x6, x6
        umulh   x6, x6, x6
        mul     x25, x1, x1
        umulh   x1, x1, x1
        mul     x26, x7, x7
        umulh   x7, x7, x7
        adds    x6, x19, x6
        adcs    x19, x20, x25
        adcs    x1, x21, x1
        adcs    x20, x22, x26
        adc     x7, x23, x7
        adds    x21, x1, x24
        adcs    x22, x20, x6
        adcs    x23, x7, x19
        adcs    x1, x1, xzr
        adcs    x20, x20, xzr
        adc     x7, x7, xzr
        adds    x13, x13, x24
        adcs    x6, x14, x6
        adcs    x14, x15, x19
        adcs    x4, x4, x21
        adcs    x12, x12, x22
        adcs    x5, x5, x23
        adcs    x1, x17, x1
        adcs    x15, xzr, x20
        adc     x7, xzr, x7
        mul     x17, x8, x9
        umulh   x19, x8, x9
        mul     x20, x8, x10
        umulh   x21, x8, x10
        mul     x22, x9, x10
        umulh   x23, x9, x10
        adds    x19, x19, x20
        adcs    x20, x21, x22
        adc     x21, x23, xzr
        adds    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adc     x22, xzr, xzr
        mul     x23, x8, x8
        umulh   x8, x8, x8
        mul     x24, x9, x9
        umulh   x9, x9, x9
        mul     x25, x10, x10
        umulh   x10, x10, x10
        adds    x8, x17, x8
        adcs    x17, x19, x24
        adcs    x9, x20, x9
        adcs    x19, x21, x25
        adc     x10, x22, x10
        subs    x13, x13, x23
        sbcs    x6, x6, x8
        sbcs    x8, x14, x17
        sbcs    x4, x4, x9
        sbcs    x9, x12, x19
        sbcs    x5, x5, x10
        sbcs    x1, x1, xzr
        sbcs    x10, x15, xzr
        sbc     x7, x7, xzr
        lsl     x12, x4, #32
        lsr     x14, x4, #32
        orr     x14, x14, x9, lsl #32
        lsr     x15, x9, #32
        orr     x15, x15, x5, lsl #32
        lsr     x17, x5, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x10, lsl #32
        lsr     x20, x10, #32
        orr     x20, x20, x7, lsl #32
        lsr     x21, x7, #32
        adds    x16, x16, x4
        adcs    x3, x3, x9
        adcs    x11, x11, x5
        adcs    x13, x13, x1
        adcs    x6, x6, x10
        adcs    x8, x8, x7
        adc     x22, xzr, xzr
        adds    x4, x14, x4
        adcs    x9, x15, x9
        adcs    x5, x17, x5
        adcs    x1, x19, x1
        adcs    x10, x20, x10
        adcs    x7, x21, x7
        adc     x23, xzr, xzr
        adds    x3, x3, x12
        adcs    x4, x11, x4
        adcs    x9, x13, x9
        adcs    x5, x6, x5
        adcs    x1, x8, x1
        adcs    x6, x22, x10
        adcs    x7, x7, xzr
        adc     x8, x23, xzr
        subs    x10, x16, x12
        sbcs    x3, x3, x14
        sbcs    x4, x4, x15
        sbcs    x9, x9, x17
        sbcs    x5, x5, x19
        sbcs    x1, x1, x20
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
        adds    x6, x10, x6
        adcs    x11, x3, x11
        adcs    x8, x4, x8
        adcs    x7, x9, x7
        adcs    x12, x5, x12
        adc     x19, x1, xzr
        adds    x10, x10, x15
        adcs    x3, x3, x13
        adcs    x4, x4, x14
        adcs    x9, x9, x16
        adcs    x5, x5, x17
        adcs    x1, x1, xzr
        csel    x6, x10, x6, cs
        csel    x3, x3, x11, cs
        csel    x4, x4, x8, cs
        csel    x7, x9, x7, cs
        csel    x5, x5, x12, cs
        csel    x1, x1, x19, cs
        stp     x6, x3, [x0]
        stp     x4, x7, [x0, #16]
        stp     x5, x1, [x0, #32]

// Restore registers

        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,64)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
