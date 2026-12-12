// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Square modulo p_384, z := (x^2) mod p_384
// Input x[6]; output z[6]
//
//    extern void bignum_sqr_p384(uint64_t z[static 6],
//                                const uint64_t x[static 6]);
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p384)
        .text

S2N_BN_SYMBOL(bignum_sqr_p384):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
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

// The 12-word square 2^384 * h + l of x is formed as in bignum_sqr_6_12,
// from the cross products x[i] * x[j], i < j, which are doubled before
// the diagonal terms x[i]^2 are added, using MULX, ADCX and ADOX. The
// low words l are written to the stack as they are completed and the high
// words h end up in [r13;r12;r11;r10;r9;r8].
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

        mov     rdx, [rsi]
        mulx    rbp, rbx, [rsi+8]
        mulx    r15, r14, [rsi+24]
        mulx    r8, r13, [rsi+40]
        mov     rdx, [rsi+24]
        mulx    r10, r9, [rsi+32]
        xor     r12d, r12d
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi]
        adcx    rbp, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsi+8]
        adcx    r14, rax
        adox    r15, rcx
        mov     rdx, [rsi+8]
        mulx    rcx, rax, [rsi+24]
        adcx    r15, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rcx
        adcx    r9, r12
        adox    r10, r12
        adcx    r10, r12
        xor     r12d, r12d
        mov     rdx, [rsi+32]
        mulx    rcx, rax, [rsi]
        adcx    r15, rax
        adox    r13, rcx
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rcx
        mov     rdx, [rsi+24]
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, r12
        mov     rdx, [rsi+32]
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        mov     eax, 0
        adox    r12, rax
        adcx    r12, rax
        xor     eax, eax
        mov     rdx, [rsi]
        mulx    rdx, rax, rdx
        mov     [rsp], rax
        adcx    rbx, rbx
        adox    rbx, rdx
        mov     rdx, [rsi+8]
        mov     [rsp+8], rbx
        mulx    rdx, rax, rdx
        adcx    rbp, rbp
        adox    rbp, rax
        adcx    r14, r14
        adox    r14, rdx
        mov     rdx, [rsi+16]
        mov     [rsp+16], rbp
        mulx    rdx, rax, rdx
        adcx    r15, r15
        adox    r15, rax
        adcx    r13, r13
        adox    r13, rdx
        mov     rdx, [rsi+24]
        mov     [rsp+24], r14
        mulx    rdx, rax, rdx
        adcx    r8, r8
        adox    r8, rax
        adcx    r9, r9
        adox    r9, rdx
        mov     rdx, [rsi+32]
        mov     [rsp+32], r15
        mulx    rdx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rdx
        mov     rdx, [rsi+40]
        mov     [rsp+40], r13
        mulx    r13, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        mov     eax, 0
        adcx    r13, rax
        adox    r13, rax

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

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
