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
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p384)
        .text

S2N_BN_SYMBOL(bignum_mul_p384):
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

// The 12-word product 2^384 * h + l of x and y is formed by rows
// x * y[i] using MULX, ADCX and ADOX as in bignum_mul_6_12, the low
// words l being written to the stack as they are completed and the high
// words h ending up in [r13;r12;r11;r10;r9;r8].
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

        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mov     [rsp], r8
        mulx    r10, rbx, [rsi+8]
        adcx    r9, rbx
        mulx    r11, rbx, [rsi+16]
        adcx    r10, rbx
        mulx    r12, rbx, [rsi+24]
        adcx    r11, rbx
        mulx    r13, rbx, [rsi+32]
        adcx    r12, rbx
        mulx    r8, rbx, [rsi+40]
        adcx    r13, rbx
        adcx    r8, rbp
        mov     rdx, [rcx+8]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+8], r9
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rbp
        adcx    r9, rbp
        mov     rdx, [rcx+16]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+16], r10
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        mov     rdx, [rcx+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+24], r11
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, rbp
        adcx    r11, rbp
        mov     rdx, [rcx+32]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+32], r12
        mulx    rbx, rax, [rsi+8]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        mov     rdx, [rcx+40]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r8, rbx
        mov     [rsp+40], r13
        mulx    rbx, rax, [rsi+8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+40]
        adcx    r12, rax
        adox    r13, rbp
        adcx    r13, rbp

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

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
