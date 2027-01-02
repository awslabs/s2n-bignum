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
// Standard x86-64 ABI: RDI = st, RSI = m, RDX = n
// Microsoft x64 ABI:   RCX = st, RDX = m, R8 = n
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"
        .intel_syntax noprefix

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(poly1305_blocks)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(poly1305_blocks)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(poly1305_blocks)
        .text

#define st rdi
#define m rsi
#define n rcx

#define h0 r8
#define h1 r9
#define h2 r10
#define r0 r11
#define r1 r12
#define s1 r13

// The 2^64 column gets two partial sums, d1 and e1, added at the end; e2 is
// the 2^128 column, which absorbs the carries out of e1.

#define d1 rbp
#define e1 r14
#define e2 rbx

S2N_BN_SYMBOL(poly1305_blocks):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)

        mov     n, rdx
        test    n, n
        jz      Lpoly1305_blocks_end
        mov     h0, [st]
        mov     h1, [st+8]
        mov     h2, [st+16]
        mov     r0, [st+24]
        mov     r1, [st+32]

// Since the clamped r1 is a multiple of 4, 2^128 * r1 == s1 (mod p)
// for s1 = r1 + r1 / 4.

        mov     s1, r1
        shr     s1, 2
        add     s1, r1

Lpoly1305_blocks_loop:

// h := h + m_i + 2^128

        add     h0, [m]
        adc     h1, [m+8]
        adc     h2, 1

// [e2,d1+e1,h0] := h0 * r0 + h1 * s1
//                  + 2^64 * (h0 * r1 + h1 * r0 + h2 * s1)
//                  + 2^128 * h2 * r0

        mov     rax, r1
        mul     h0
        mov     e1, rax
        mov     e2, rdx

        mov     rax, r0
        mul     h0
        mov     h0, rax
        mov     d1, rdx

        mov     rax, r0
        mul     h1
        add     e1, rax
        adc     e2, rdx

        mov     rax, s1
        mul     h1
        add     h0, rax
        adc     d1, rdx

        mov     rax, h2
        imul    rax, s1
        imul    h2, r0
        add     e1, rax
        adc     e2, h2

        mov     h1, d1
        add     h1, e1
        adc     e2, 0

// Fold the part of e2 at and above 2^130 back in as 5 * (e2 / 4)

        mov     h2, e2
        and     h2, 3
        shr     e2, 2
        lea     rax, [e2+4*e2]
        add     h0, rax
        adc     h1, 0
        adc     h2, 0

        add     m, 16
        dec     n
        jnz     Lpoly1305_blocks_loop

        mov     [st], h0
        mov     [st+8], h1
        mov     [st+16], h2

Lpoly1305_blocks_end:
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(poly1305_blocks)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
