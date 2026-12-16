// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_384, z := (x * y) mod p_384
// Inputs x[6], y[6]; output z[6]
//
//    extern void bignum_mul_p384_alt(uint64_t z[static 6],
//                                    const uint64_t x[static 6],
//                                    const uint64_t y[static 6]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p384_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p384_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p384_alt)
        .text

S2N_BN_SYMBOL(bignum_mul_p384_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// Save more registers to play with and make room for the low half of
// the 12-word product

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(48)

// Copy y into a safe register to start with

        mov     rcx, rdx

// The 12-word product 2^384 * h + l of x and y is formed column by column
// using MUL as in bignum_mul_6_12_alt, the low words l being written to
// the stack as they are completed and the high words h ending up in
// [r13;r12;r11;r10;r9;r8].
//
// The product is then reduced using the special form of p_384. Since
// p_384 = 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, we have
// 2^384 == c (mod p_384), and h * c = h + 2^128 * h + 2^64 * s - s, where
// s = 2^32 * h is a 7-word value formed with shl, shld and shr. The first
// fold computes r1 = l + h * c + 2^384 < 2^513 as e + l + h + 2^128 * h +
// 2^384 where e = 2^64 * s - s; the extra 2^384, congruent to c, makes the
// part g of r1 above 2^384 at least 1 (and at most c + 1). The second fold
// adds g * c, formed in the same way, to the low 384 bits of r1, giving r
// with c <= r < 2^384 + 2^259 and r == x + c (mod p_384). The fully reduced
// result is then r - 2^384 if r >= 2^384 and r - c otherwise, a
// subtraction of c masked by bit 384 of r, with no comparison with p_384
// needed. This works for any inputs < 2^384, whether or not they are
// reduced mod p_384. The same
// reduction code is used in bignum_mul_p384, bignum_sqr_p384,
// bignum_mul_p384_alt and bignum_sqr_p384_alt.

        mov     rax, [rsi]
        mul     QWORD PTR [rcx]
        mov     [rsp], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsi+8]
        mul     QWORD PTR [rcx]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0
        mov     [rsp+8], rbx
        xor     ebx, ebx
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+16]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsi+8]
        mul     QWORD PTR [rcx+8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0
        mov     rax, [rsi+16]
        mul     QWORD PTR [rcx]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0
        mov     [rsp+16], rbp
        xor     ebp, ebp
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+24]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsi+8]
        mul     QWORD PTR [rcx+16]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0
        mov     rax, [rsi+16]
        mul     QWORD PTR [rcx+8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0
        mov     rax, [rsi+24]
        mul     QWORD PTR [rcx]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0
        mov     [rsp+24], r14
        xor     r8d, r8d
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+32]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsi+8]
        mul     QWORD PTR [rcx+24]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0
        mov     rax, [rsi+16]
        mul     QWORD PTR [rcx+16]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0
        mov     rax, [rsi+24]
        mul     QWORD PTR [rcx+8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0
        mov     rax, [rsi+32]
        mul     QWORD PTR [rcx]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0
        mov     [rsp+32], rbx
        xor     r9d, r9d
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+40]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsi+8]
        mul     QWORD PTR [rcx+32]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0
        mov     rax, [rsi+16]
        mul     QWORD PTR [rcx+24]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0
        mov     rax, [rsi+24]
        mul     QWORD PTR [rcx+16]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0
        mov     rax, [rsi+32]
        mul     QWORD PTR [rcx+8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0
        mov     rax, [rsi+40]
        mul     QWORD PTR [rcx]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0
        mov     [rsp+40], rbp
        xor     r10d, r10d
        mov     rax, [rsi+8]
        mul     QWORD PTR [rcx+40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsi+16]
        mul     QWORD PTR [rcx+32]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0
        mov     rax, [rsi+24]
        mul     QWORD PTR [rcx+24]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0
        mov     rax, [rsi+32]
        mul     QWORD PTR [rcx+16]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0
        mov     rax, [rsi+40]
        mul     QWORD PTR [rcx+8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0
        xor     r11d, r11d
        mov     rax, [rsi+16]
        mul     QWORD PTR [rcx+40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsi+24]
        mul     QWORD PTR [rcx+32]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0
        mov     rax, [rsi+32]
        mul     QWORD PTR [rcx+24]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0
        mov     rax, [rsi+40]
        mul     QWORD PTR [rcx+16]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0
        xor     r12d, r12d
        mov     rax, [rsi+24]
        mul     QWORD PTR [rcx+40]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+32]
        mul     QWORD PTR [rcx+32]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0
        mov     rax, [rsi+40]
        mul     QWORD PTR [rcx+24]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0
        xor     r13d, r13d
        mov     rax, [rsi+32]
        mul     QWORD PTR [rcx+40]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+40]
        mul     QWORD PTR [rcx+32]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0
        mov     rax, [rsi+40]
        mul     QWORD PTR [rcx+40]
        add     r12, rax
        adc     r13, rdx

// Fold 1: form s = 2^32 * h in [r14;rsi;rbp;rdx;rcx;rbx;rax]

        mov     rax, r8
        shl     rax, 32
        mov     rbx, r9
        shld    rbx, r8, 32
        mov     rcx, r10
        shld    rcx, r9, 32
        mov     rdx, r11
        shld    rdx, r10, 32
        mov     rbp, r12
        shld    rbp, r11, 32
        mov     rsi, r13
        shld    rsi, r12, 32
        mov     r14, r13
        shr     r14, 32

// and e = 2^64 * s - s in [r14;rsi;rbp;rdx;rcx;rbx;rax;r15]

        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0

// Add l, h, 2^128 * h and 2^384, giving the 9-word r1 = l + c * h + 2^384
// in [r8;r14;rsi;rbp;rdx;rcx;rbx;rax;r15]

        add     r15, [rsp]
        adc     rax, [rsp+8]
        adc     rbx, [rsp+16]
        adc     rcx, [rsp+24]
        adc     rdx, [rsp+32]
        adc     rbp, [rsp+40]
        adc     rsi, 1
        adc     r14, 0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0
        adc     r14, 0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0
        adc     r8, r8

// Fold 2: with g = [r8;r14;rsi] (r1 DIV 2^384, from 1 to c + 1), form
// s' = 2^32 * g in [r11;r10;r9] (the top word g2 is at most 1)

        mov     r9, rsi
        shl     r9, 32
        mov     r10, r14
        shld    r10, rsi, 32
        mov     r11, r8
        shld    r11, r14, 32

// and e' = 2^64 * s' - s' in [r11;r10;r9;r12]

        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0

// Add g and 2^128 * g, giving g * c in [r8;r11;r10;r9;r12]

        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0

// Add it to r1 MOD 2^384, giving r = r1 MOD 2^384 + g * c, so
// c <= r < 2^384 + 2^259 and r == x + c (mod p_384),
// in [r13;rbp;rdx;rcx;rbx;rax;r15]

        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0
        mov     r13d, 0
        adc     r13, -1

// Final correction: r == x + c (mod p_384) with c <= r < 2^384 + 2^259,
// so the reduced result is r - 2^384 if bit 384 of r is set, otherwise
// r - c. The mask r13 = (bit 384 of r) - 1 is all ones iff r < 2^384,
// so subtract c AND r13 from the low 384 bits of r.

        mov     r9, 0xffffffff00000001
        and     r9, r13
        mov     r10d, r13d
        mov     r11, r13
        neg     r11
        sub     r15, r9
        sbb     rax, r10
        sbb     rbx, r11
        sbb     rcx, 0
        sbb     rdx, 0
        sbb     rbp, 0

// Store the result

        mov     [rdi], r15
        mov     [rdi+8], rax
        mov     [rdi+16], rbx
        mov     [rdi+24], rcx
        mov     [rdi+32], rdx
        mov     [rdi+40], rbp

// Restore registers and return

        CFI_INC_RSP(48)
        CFI_POP(r15)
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

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p384_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
