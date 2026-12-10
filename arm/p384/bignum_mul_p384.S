// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_384, z := (x * y) mod p_384
// Inputs x[6], y[6]; output z[6]
//
//    extern void bignum_mul_p384(uint64_t z[static 6],
//                                const uint64_t x[static 6],
//                                const uint64_t y[static 6]);
//
// Standard ARM ABI: X0 = z, X1 = x, X2 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p384)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_mul_p384):
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2N(x19,x20,112)
        CFI_STACKSAVE2(x21,x22,16)
        CFI_STACKSAVE2(x23,x24,32)
        CFI_STACKSAVE2(x25,x26,48)
        CFI_STACKSAVE1Z(x27,64)

// Main computation
//
// This version is aimed at cores like Neoverse N1 where the scalar multiplier
// is relatively slow, so the 12-word product uses one level of Karatsuba on
// 3-word halves. Writing x = 2^192 * xh + xl and y = 2^192 * yh + yl,
//
//   x * y = L + 2^192 * (L + H + (xh - xl) * (yl - yh)) + 2^384 * H
//
// where L = xl * yl and H = xh * yh. The middle product is computed as
// M = |xh - xl| * |yl - yh| with its sign kept as a mask. Each of the 3x3
// products L, M and H is computed by the "arbitrary-degree Karatsuba" (ADK)
// method as in bignum_mul_6_12: the three diagonal products a[i] * b[i] plus
// three products (a[i] - a[j]) * (b[j] - b[i]) of signed differences. This
// needs 36 multiplier instructions (mul and umulh) in all rather than 72.
// The products are accumulated in the order L, M, H; the low three words of
// L are kept on the stack until the reduction.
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
        ldp     x7, x8, [x1, #32]
        ldp     x9, x10, [x2]
        ldp     x11, x12, [x2, #16]
        ldp     x13, x14, [x2, #32]
        subs    x6, x6, x3
        sbcs    x7, x7, x4
        sbcs    x8, x8, x5
        csetm   x15, cc
        eor     x6, x6, x15
        eor     x7, x7, x15
        eor     x8, x8, x15
        subs    x6, x6, x15
        sbcs    x7, x7, x15
        sbc     x8, x8, x15
        subs    x12, x9, x12
        sbcs    x13, x10, x13
        sbcs    x14, x11, x14
        csetm   x16, cc
        eor     x12, x12, x16
        eor     x13, x13, x16
        eor     x14, x14, x16
        subs    x12, x12, x16
        sbcs    x13, x13, x16
        sbc     x14, x14, x16
        eor     x15, x15, x16
        mul     x16, x3, x9
        mul     x17, x4, x10
        mul     x19, x5, x11
        umulh   x20, x3, x9
        umulh   x21, x4, x10
        umulh   x22, x5, x11
        adds    x17, x20, x17
        adcs    x19, x21, x19
        adc     x20, x22, xzr
        adds    x21, x17, x16
        adcs    x22, x19, x17
        adcs    x23, x20, x19
        adc     x24, x20, xzr
        adds    x22, x22, x16
        adcs    x17, x23, x17
        adcs    x19, x24, x19
        adc     x20, x20, xzr
        subs    x23, x3, x4
        cneg    x23, x23, cc
        csetm   x24, cc
        subs    x25, x10, x9
        cneg    x25, x25, cc
        mul     x26, x23, x25
        umulh   x23, x23, x25
        cinv    x24, x24, cc
        eor     x23, x23, x24
        eor     x25, x26, x24
        cmn     x24, #1
        adcs    x21, x21, x25
        adcs    x22, x22, x23
        adcs    x17, x17, x24
        adcs    x19, x19, x24
        adc     x20, x20, x24
        subs    x3, x3, x5
        cneg    x3, x3, cc
        csetm   x23, cc
        subs    x9, x11, x9
        cneg    x9, x9, cc
        mul     x24, x3, x9
        umulh   x3, x3, x9
        cinv    x9, x23, cc
        eor     x3, x3, x9
        eor     x23, x24, x9
        cmn     x9, #1
        adcs    x22, x22, x23
        adcs    x3, x17, x3
        adcs    x17, x19, x9
        adc     x9, x20, x9
        subs    x4, x4, x5
        cneg    x4, x4, cc
        csetm   x5, cc
        subs    x10, x11, x10
        cneg    x10, x10, cc
        mul     x11, x4, x10
        umulh   x4, x4, x10
        cinv    x5, x5, cc
        eor     x4, x4, x5
        eor     x10, x11, x5
        cmn     x5, #1
        adcs    x3, x3, x10
        adcs    x4, x17, x4
        adc     x5, x9, x5
        stp     x16, x21, [sp, #80]
        str     x22, [sp, #96]
        adds    x9, x16, x3
        adcs    x10, x21, x4
        adcs    x11, x22, x5
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adc     x16, xzr, xzr
        mul     x17, x6, x12
        mul     x19, x7, x13
        mul     x20, x8, x14
        umulh   x21, x6, x12
        umulh   x22, x7, x13
        umulh   x23, x8, x14
        adds    x19, x21, x19
        adcs    x20, x22, x20
        adc     x21, x23, xzr
        adds    x22, x19, x17
        adcs    x23, x20, x19
        adcs    x24, x21, x20
        adc     x25, x21, xzr
        adds    x23, x23, x17
        adcs    x19, x24, x19
        adcs    x20, x25, x20
        adc     x21, x21, xzr
        subs    x24, x6, x7
        cneg    x24, x24, cc
        csetm   x25, cc
        subs    x26, x13, x12
        cneg    x26, x26, cc
        mul     x27, x24, x26
        umulh   x24, x24, x26
        cinv    x25, x25, cc
        eor     x24, x24, x25
        eor     x26, x27, x25
        cmn     x25, #1
        adcs    x22, x22, x26
        adcs    x23, x23, x24
        adcs    x19, x19, x25
        adcs    x20, x20, x25
        adc     x21, x21, x25
        subs    x6, x6, x8
        cneg    x6, x6, cc
        csetm   x24, cc
        subs    x12, x14, x12
        cneg    x12, x12, cc
        mul     x25, x6, x12
        umulh   x6, x6, x12
        cinv    x12, x24, cc
        eor     x6, x6, x12
        eor     x24, x25, x12
        cmn     x12, #1
        adcs    x23, x23, x24
        adcs    x6, x19, x6
        adcs    x19, x20, x12
        adc     x12, x21, x12
        subs    x7, x7, x8
        cneg    x7, x7, cc
        csetm   x8, cc
        subs    x13, x14, x13
        cneg    x13, x13, cc
        mul     x14, x7, x13
        umulh   x7, x7, x13
        cinv    x8, x8, cc
        eor     x7, x7, x8
        eor     x13, x14, x8
        cmn     x8, #1
        adcs    x6, x6, x13
        adcs    x7, x19, x7
        adc     x8, x12, x8
        cmn     x15, #1
        eor     x12, x17, x15
        eor     x13, x22, x15
        eor     x14, x23, x15
        eor     x6, x6, x15
        eor     x7, x7, x15
        eor     x8, x8, x15
        adcs    x9, x9, x12
        adcs    x10, x10, x13
        adcs    x11, x11, x14
        adcs    x3, x3, x6
        adcs    x4, x4, x7
        adcs    x5, x5, x8
        adcs    x6, x16, x15
        adc     x7, xzr, x15
        ldr     x8, [x1, #24]
        ldr     x12, [x1, #32]
        ldr     x13, [x1, #40]
        ldr     x14, [x2, #24]
        ldr     x15, [x2, #32]
        ldr     x16, [x2, #40]
        mul     x17, x8, x14
        mul     x19, x12, x15
        mul     x20, x13, x16
        umulh   x8, x8, x14
        umulh   x12, x12, x15
        umulh   x13, x13, x16
        adds    x8, x8, x19
        adcs    x12, x12, x20
        adc     x13, x13, xzr
        adds    x14, x8, x17
        adcs    x15, x12, x8
        adcs    x16, x13, x12
        adc     x19, x13, xzr
        adds    x15, x15, x17
        adcs    x8, x16, x8
        adcs    x12, x19, x12
        adc     x13, x13, xzr
        ldp     x16, x19, [x1, #24]
        ldp     x20, x21, [x2, #24]
        subs    x16, x16, x19
        cneg    x16, x16, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x16, x20
        umulh   x16, x16, x20
        cinv    x19, x19, cc
        eor     x16, x16, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x14, x14, x20
        adcs    x15, x15, x16
        adcs    x8, x8, x19
        adcs    x12, x12, x19
        adc     x13, x13, x19
        ldr     x16, [x1, #24]
        ldr     x19, [x1, #40]
        ldr     x20, [x2, #24]
        ldr     x21, [x2, #40]
        subs    x16, x16, x19
        cneg    x16, x16, cc
        csetm   x19, cc
        subs    x20, x21, x20
        cneg    x20, x20, cc
        mul     x21, x16, x20
        umulh   x16, x16, x20
        cinv    x19, x19, cc
        eor     x16, x16, x19
        eor     x20, x21, x19
        cmn     x19, #1
        adcs    x15, x15, x20
        adcs    x8, x8, x16
        adcs    x12, x12, x19
        adc     x13, x13, x19
        ldp     x1, x16, [x1, #32]
        ldp     x2, x19, [x2, #32]
        subs    x1, x1, x16
        cneg    x1, x1, cc
        csetm   x16, cc
        subs    x2, x19, x2
        cneg    x2, x2, cc
        mul     x19, x1, x2
        umulh   x1, x1, x2
        cinv    x2, x16, cc
        eor     x1, x1, x2
        eor     x16, x19, x2
        cmn     x2, #1
        adcs    x8, x8, x16
        adcs    x1, x12, x1
        adc     x2, x13, x2
        adds    x12, x8, x17
        adcs    x13, x1, x14
        adcs    x16, x2, x15
        adcs    x8, x8, xzr
        adcs    x1, x1, xzr
        adc     x2, x2, xzr
        adds    x9, x9, x17
        adcs    x10, x10, x14
        adcs    x11, x11, x15
        adcs    x3, x3, x12
        adcs    x4, x4, x13
        adcs    x5, x5, x16
        adcs    x6, x6, x8
        adcs    x1, x7, x1
        adc     x2, x7, x2
        ldp     x7, x8, [sp, #80]
        ldr     x12, [sp, #96]
        lsl     x13, x3, #32
        lsr     x14, x3, #32
        orr     x14, x14, x4, lsl #32
        lsr     x15, x4, #32
        orr     x15, x15, x5, lsl #32
        lsr     x16, x5, #32
        orr     x16, x16, x6, lsl #32
        lsr     x17, x6, #32
        orr     x17, x17, x1, lsl #32
        lsr     x19, x1, #32
        orr     x19, x19, x2, lsl #32
        lsr     x20, x2, #32
        adds    x7, x7, x3
        adcs    x8, x8, x4
        adcs    x12, x12, x5
        adcs    x9, x9, x6
        adcs    x10, x10, x1
        adcs    x11, x11, x2
        adc     x21, xzr, xzr
        adds    x3, x14, x3
        adcs    x4, x15, x4
        adcs    x5, x16, x5
        adcs    x6, x17, x6
        adcs    x1, x19, x1
        adcs    x2, x20, x2
        adc     x22, xzr, xzr
        adds    x8, x8, x13
        adcs    x3, x12, x3
        adcs    x4, x9, x4
        adcs    x5, x10, x5
        adcs    x6, x11, x6
        adcs    x1, x21, x1
        adcs    x2, x2, xzr
        adc     x9, x22, xzr
        subs    x7, x7, x13
        sbcs    x8, x8, x14
        sbcs    x3, x3, x15
        sbcs    x4, x4, x16
        sbcs    x5, x5, x17
        sbcs    x6, x6, x19
        sbcs    x1, x1, x20
        sbcs    x2, x2, xzr
        sbc     x9, x9, xzr
        lsl     x10, x1, #32
        lsr     x11, x1, #32
        orr     x11, x11, x2, lsl #32
        lsr     x12, x2, #32
        orr     x12, x12, x9, lsl #32
        adds    x13, x2, x10
        adcs    x14, x1, x11
        adcs    x2, x2, x12
        adc     x15, x9, xzr
        sub     x9, x12, x9
        subs    x1, x1, x10
        sbcs    x10, x13, x11
        sbcs    x9, x14, x9
        sbcs    x2, x2, xzr
        sbc     x11, x15, xzr
        mov     x12, #0xffffffff
        mov     x13, #1
        subs    x14, x1, x12
        adcs    x12, x10, x12
        adcs    x13, x9, x13
        adcs    x15, x2, xzr
        adc     x16, x11, xzr
        adds    x1, x7, x1
        adcs    x10, x8, x10
        adcs    x9, x3, x9
        adcs    x2, x4, x2
        adcs    x11, x5, x11
        adc     x17, x6, xzr
        adds    x7, x7, x14
        adcs    x8, x8, x12
        adcs    x3, x3, x13
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x6, x6, xzr
        csel    x1, x7, x1, cs
        csel    x7, x8, x10, cs
        csel    x3, x3, x9, cs
        csel    x2, x4, x2, cs
        csel    x4, x5, x11, cs
        csel    x5, x6, x17, cs
        stp     x1, x7, [x0]
        stp     x3, x2, [x0, #16]
        stp     x4, x5, [x0, #32]

// Restore registers and deallocate temporaries

        CFI_STACKLOAD1Z(x27,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,112)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
