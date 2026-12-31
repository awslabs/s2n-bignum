// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Poly1305 absorption of n full 16-byte blocks, h := (h + m_i + 2^128) * r
// Inputs st[5], m[16*n], n; output st[3]
//
// The state st holds the accumulator h = st[0] + 2^64 * st[1] + 2^128 * st[2]
// and the clamped key r = st[3] + 2^64 * st[4] of RFC 8439. For each 16-byte
// little-endian block m_i of the input in turn, h is replaced by a value
// congruent to (h + m_i + 2^128) * r modulo p = 2^130 - 5. The accumulator is
// only partially reduced: st[2] < 8 is required on input and holds on output.
// The final reduction modulo p and the addition of s are left to the caller.
//
// extern void poly1305_blocks(uint64_t st[static 5], const uint8_t *m,
//                             uint64_t n);
//
// Standard ARM ABI: X0 = st, X1 = m, X2 = n
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(poly1305_blocks)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(poly1305_blocks)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(poly1305_blocks)
        .text
        .balign 4

#define st x0
#define m x1
#define n x2

#define h0 x3
#define h1 x4
#define h2 x5
#define r0 x6
#define r1 x7
#define s1 x8
#define one x9
#define d0 x10
#define d1 x11
#define d2 x12
#define t0 x13
#define t1 x14

// Clamping makes r0, r1 < 2^60 and r1 divisible by 4, so with s1 = 5 * r1 / 4
// the product (h + m_i + 2^128) * r is congruent to d0 + 2^64 * d1 + 2^128 * d2
// below, and d2 < 2^64 / 5 since the high word of h + m_i + 2^128 is at most 9.
// Folding 5 * (d2 >> 2) back into the low words leaves a top word of at most 4.

S2N_BN_SYMBOL(poly1305_blocks):
        CFI_START

        cbz     n, Lpoly1305_blocks_end

        ldp     h0, h1, [st]
        ldr     h2, [st, #16]
        ldp     r0, r1, [st, #24]
        add     s1, r1, r1, lsr #2
        mov     one, #1

Lpoly1305_blocks_loop:
        ldp     t0, t1, [m], #16
        adds    h0, h0, t0
        adcs    h1, h1, t1
        adc     h2, h2, one

        mul     d0, h0, r0
        umulh   d1, h0, r0
        mul     t0, h1, s1
        umulh   t1, h1, s1
        adds    d0, d0, t0
        adc     d1, d1, t1

        mul     t0, h0, r1
        umulh   d2, h0, r1
        adds    d1, d1, t0
        adc     d2, d2, xzr

        mul     t0, h1, r0
        umulh   t1, h1, r0
        adds    d1, d1, t0
        adc     d2, d2, t1

        mul     t0, h2, s1
        mul     t1, h2, r0
        adds    d1, d1, t0
        adc     d2, d2, t1

        and     h2, d2, #3
        lsr     t0, d2, #2
        add     t0, t0, t0, lsl #2
        adds    h0, d0, t0
        adcs    h1, d1, xzr
        adc     h2, h2, xzr

        subs    n, n, #1
        bne     Lpoly1305_blocks_loop

        stp     h0, h1, [st]
        str     h2, [st, #16]

Lpoly1305_blocks_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(poly1305_blocks)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
