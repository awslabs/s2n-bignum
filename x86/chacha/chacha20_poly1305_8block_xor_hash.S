// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// ChaCha20 encryption of eight blocks stitched with Poly1305 of 32 blocks
// Inputs in[512], key[8], counter[4], st[5], hm[512]; output out[512], st[3]
//
// Does the work of chacha20_8block_xor(out, in, key, counter) followed by
// poly1305_blocks(st, hm, 32), interleaving the two so that the vector and
// scalar units run together. Thus out := in XOR the ChaCha20 keystream of
// RFC 8439 for block counters counter[0], ..., counter[0] + 7 modulo 2^32, and
// the Poly1305 accumulator h in st[0..2] absorbs the 32 16-byte blocks of hm
// using the clamped key r in st[3..4], with st[2] < 8 required on input and
// holding on output, as for poly1305_blocks. All of hm is read before any of
// out is written, so hm may be any readable buffer, including in or out. For
// decryption hm is the ciphertext in; for encryption it can be the output of
// the previous call. The output may be the same buffer as the input but may
// not otherwise overlap it. Requires AVX2.
//
// extern void chacha20_poly1305_8block_xor_hash(uint8_t out[static 512],
//                                               const uint8_t in[static 512],
//                                               const uint32_t key[static 8],
//                                               const uint32_t counter[static 4],
//                                               uint64_t st[static 5],
//                                               const uint8_t hm[static 512]);
//
// Standard x86-64 ABI: RDI = out, RSI = in, RDX = key, RCX = counter,
//                      R8 = st, R9 = hm
// Microsoft x64 ABI:   RCX = out, RDX = in, R8 = key, R9 = counter,
//                      [RSP+40] = st, [RSP+48] = hm
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"
        .intel_syntax noprefix

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(chacha20_poly1305_8block_xor_hash)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(chacha20_poly1305_8block_xor_hash)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(chacha20_poly1305_8block_xor_hash)
        .text

// Poly1305 registers, as in poly1305_blocks

#define h0 r8
#define h1 r9
#define h2 r10
#define r0 r11
#define r1 r12
#define s1 r13
#define d1 rbp
#define e1 r14
#define e2 rbx
#define m rcx

        .balign 4

// The eight blocks are computed side by side: ymm register i holds word i of
// the state of all eight blocks, with block j in lane j, except that words
// 8-11 are two at a time in ymm8 and ymm9 with the other two in the stack
// frame, which frees ymm10 and ymm11 as temporaries. Each step of the double
// round does two quarter rounds together. Rotations by 12 and 7 are a shift
// pair and an OR, and by 16 and 8 vpshufb byte permutations whose mask sits
// in ymm10 or ymm11, reloaded from the stack frame into whichever of the two
// the shifts have just finished with. The constants are written to the stack
// frame with immediate stores and broadcast back, which keeps the setup off
// the shuffle port. At the end the input state is added back, then each
// group of four state vectors is transposed into rows of 16 bytes, two blocks
// per vector (blocks j and j+4), and each row is XORed with the input 16
// bytes at a time.
//
// The ChaCha20 part is chacha20_8block_xor, except that the double round
// counter is in r15. The Poly1305 part is the loop body of poly1305_blocks
// with m in rcx, done twice before the double rounds and three times in each
// of the ten double rounds, between thirds of its vector code. The st pointer
// is kept in the stack frame at 0x2c0.
//
// Stack frame (relative to rsp after the allocation):
//   0x000-0x1ff  the 16 input state vectors
//   0x200-0x21f  vpshufb mask for a rotation by 16 in each 32-bit lane
//   0x220-0x23f  vpshufb mask for a rotation by 8 in each 32-bit lane
//   0x240-0x2bf  the current words 8-11 not held in ymm8 and ymm9
//   0x2c0-0x2c7  the st pointer

S2N_BN_SYMBOL(chacha20_poly1305_8block_xor_hash):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(176)
        CFI_STACKSAVEU(xmm6,0)
        CFI_STACKSAVEU(xmm7,16)
        CFI_STACKSAVEU(xmm8,32)
        CFI_STACKSAVEU(xmm9,48)
        CFI_STACKSAVEU(xmm10,64)
        CFI_STACKSAVEU(xmm11,80)
        CFI_STACKSAVEU(xmm12,96)
        CFI_STACKSAVEU(xmm13,112)
        CFI_STACKSAVEU(xmm14,128)
        CFI_STACKSAVEU(xmm15,144)
        CFI_STACKSAVE(rdi,160)
        CFI_STACKSAVE(rsi,168)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
        mov     rcx, r9
        mov     r8, [rsp+216]
        mov     r9, [rsp+224]
#endif

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(0x2c8)
        mov     [rsp+0x2c0], r8

// Initial state: constants, key, block counters and nonce

        mov           eax, 0x61707865
        mov           [rsp+0x0], eax
        vpbroadcastd  ymm0, DWORD PTR [rsp+0x0]
        mov           eax, 0x3320646e
        mov           [rsp+0x20], eax
        vpbroadcastd  ymm1, DWORD PTR [rsp+0x20]
        mov           eax, 0x79622d32
        mov           [rsp+0x40], eax
        vpbroadcastd  ymm2, DWORD PTR [rsp+0x40]
        mov           eax, 0x6b206574
        mov           [rsp+0x60], eax
        vpbroadcastd  ymm3, DWORD PTR [rsp+0x60]
        vpbroadcastd  ymm4, [rdx+0]
        vpbroadcastd  ymm5, [rdx+4]
        vpbroadcastd  ymm6, [rdx+8]
        vpbroadcastd  ymm7, [rdx+12]
        vpbroadcastd  ymm8, [rdx+16]
        vpbroadcastd  ymm9, [rdx+20]
        vpbroadcastd  ymm10, [rdx+24]
        vpbroadcastd  ymm11, [rdx+28]
        vpbroadcastd  ymm12, [rcx+0]
        vpbroadcastd  ymm13, [rcx+4]
        vpbroadcastd  ymm14, [rcx+8]
        vpbroadcastd  ymm15, [rcx+12]

// Save the input state; words 10 and 11 also to their working slots

        vmovdqu       [rsp+0x0], ymm0
        vmovdqu       [rsp+0x20], ymm1
        vmovdqu       [rsp+0x40], ymm2
        vmovdqu       [rsp+0x60], ymm3
        vmovdqu       [rsp+0x80], ymm4
        vmovdqu       [rsp+0xa0], ymm5
        vmovdqu       [rsp+0xc0], ymm6
        vmovdqu       [rsp+0xe0], ymm7
        vmovdqu       [rsp+0x100], ymm8
        vmovdqu       [rsp+0x120], ymm9
        vmovdqu       [rsp+0x140], ymm10
        vmovdqu       [rsp+0x160], ymm11
        vmovdqu       [rsp+0x1a0], ymm13
        vmovdqu       [rsp+0x1c0], ymm14
        vmovdqu       [rsp+0x1e0], ymm15
        vmovdqu       [rsp+0x280], ymm10
        vmovdqu       [rsp+0x2a0], ymm11

// Add the lane numbers 0-7 to the block counters; the rotation masks

        mov           rax, 0x0706050403020100
        mov           QWORD PTR [rsp+0x180], rax
        vpmovzxbd     ymm10, QWORD PTR [rsp+0x180]
        vpaddd        ymm12, ymm12, ymm10
        vmovdqu       [rsp+0x180], ymm12
        mov           rax, 0x605040702010003
        mov           QWORD PTR [rsp+0x220], rax
        mov           rax, 0xe0d0c0f0a09080b
        mov           QWORD PTR [rsp+0x228], rax
        vpbroadcastq  ymm10, QWORD PTR [rsp+0x220]
        vpbroadcastq  ymm11, QWORD PTR [rsp+0x228]
        vpblendd      ymm10, ymm10, ymm11, 0xcc
        vmovdqu       [rsp+0x220], ymm10
        mov           rax, 0x504070601000302
        mov           QWORD PTR [rsp+0x200], rax
        mov           rax, 0xd0c0f0e09080b0a
        mov           QWORD PTR [rsp+0x208], rax
        vpbroadcastq  ymm11, QWORD PTR [rsp+0x200]
        vpbroadcastq  ymm10, QWORD PTR [rsp+0x208]
        vpblendd      ymm11, ymm11, ymm10, 0xcc
        vmovdqu       [rsp+0x200], ymm11

// Poly1305 state, then the first two blocks

        mov     rax, r8
        mov     m, r9
        mov     h0, [rax]
        mov     h1, [rax+8]
        mov     h2, [rax+16]
        mov     r0, [rax+24]
        mov     r1, [rax+32]
        mov     s1, r1
        shr     s1, 2
        add     s1, r1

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

// Ten double rounds, each with three Poly1305 blocks

        mov           r15d, 10
Lchacha20_poly1305_8block_xor_hash_loop:

// Column round, words 8 and 9 in ymm8 and ymm9 then words 10 and 11

        vpaddd        ymm0, ymm0, ymm4
        vpxor         ymm12, ymm12, ymm0
        vpshufb       ymm12, ymm12, ymm11
        vpaddd        ymm1, ymm1, ymm5
        vpxor         ymm13, ymm13, ymm1
        vpshufb       ymm13, ymm13, ymm11
        vpaddd        ymm8, ymm8, ymm12
        vpxor         ymm4, ymm4, ymm8
        vpslld        ymm10, ymm4, 12
        vpsrld        ymm4, ymm4, 20
        vpor          ymm4, ymm4, ymm10
        vmovdqu       ymm10, [rsp+0x220]
        vpaddd        ymm9, ymm9, ymm13
        vpxor         ymm5, ymm5, ymm9
        vpslld        ymm11, ymm5, 12
        vpsrld        ymm5, ymm5, 20
        vpor          ymm5, ymm5, ymm11
        vpaddd        ymm0, ymm0, ymm4
        vpxor         ymm12, ymm12, ymm0
        vpshufb       ymm12, ymm12, ymm10
        vpaddd        ymm1, ymm1, ymm5
        vpxor         ymm13, ymm13, ymm1
        vpshufb       ymm13, ymm13, ymm10
        vpaddd        ymm8, ymm8, ymm12
        vpxor         ymm4, ymm4, ymm8
        vpslld        ymm11, ymm4, 7
        vpsrld        ymm4, ymm4, 25
        vpor          ymm4, ymm4, ymm11
        vmovdqu       ymm11, [rsp+0x200]
        vpaddd        ymm9, ymm9, ymm13
        vpxor         ymm5, ymm5, ymm9
        vpslld        ymm10, ymm5, 7
        vpsrld        ymm5, ymm5, 25
        vpor          ymm5, ymm5, ymm10
        vmovdqu       [rsp+0x240], ymm8
        vmovdqu       [rsp+0x260], ymm9
        vmovdqu       ymm8, [rsp+0x280]
        vmovdqu       ymm9, [rsp+0x2a0]
        vpaddd        ymm2, ymm2, ymm6
        vpxor         ymm14, ymm14, ymm2
        vpshufb       ymm14, ymm14, ymm11
        vpaddd        ymm3, ymm3, ymm7
        vpxor         ymm15, ymm15, ymm3
        vpshufb       ymm15, ymm15, ymm11
        vpaddd        ymm8, ymm8, ymm14
        vpxor         ymm6, ymm6, ymm8
        vpslld        ymm10, ymm6, 12
        vpsrld        ymm6, ymm6, 20

// Poly1305 block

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

        vpor          ymm6, ymm6, ymm10
        vmovdqu       ymm10, [rsp+0x220]
        vpaddd        ymm9, ymm9, ymm15
        vpxor         ymm7, ymm7, ymm9
        vpslld        ymm11, ymm7, 12
        vpsrld        ymm7, ymm7, 20
        vpor          ymm7, ymm7, ymm11
        vpaddd        ymm2, ymm2, ymm6
        vpxor         ymm14, ymm14, ymm2
        vpshufb       ymm14, ymm14, ymm10
        vpaddd        ymm3, ymm3, ymm7
        vpxor         ymm15, ymm15, ymm3
        vpshufb       ymm15, ymm15, ymm10
        vpaddd        ymm8, ymm8, ymm14
        vpxor         ymm6, ymm6, ymm8
        vpslld        ymm11, ymm6, 7
        vpsrld        ymm6, ymm6, 25
        vpor          ymm6, ymm6, ymm11
        vmovdqu       ymm11, [rsp+0x200]
        vpaddd        ymm9, ymm9, ymm15
        vpxor         ymm7, ymm7, ymm9
        vpslld        ymm10, ymm7, 7
        vpsrld        ymm7, ymm7, 25
        vpor          ymm7, ymm7, ymm10

// Diagonal round, words 10 and 11 in ymm8 and ymm9 then words 8 and 9

        vpaddd        ymm0, ymm0, ymm5
        vpxor         ymm15, ymm15, ymm0
        vpshufb       ymm15, ymm15, ymm11
        vpaddd        ymm1, ymm1, ymm6
        vpxor         ymm12, ymm12, ymm1
        vpshufb       ymm12, ymm12, ymm11
        vpaddd        ymm8, ymm8, ymm15
        vpxor         ymm5, ymm5, ymm8
        vpslld        ymm10, ymm5, 12
        vpsrld        ymm5, ymm5, 20
        vpor          ymm5, ymm5, ymm10
        vmovdqu       ymm10, [rsp+0x220]
        vpaddd        ymm9, ymm9, ymm12
        vpxor         ymm6, ymm6, ymm9
        vpslld        ymm11, ymm6, 12
        vpsrld        ymm6, ymm6, 20
        vpor          ymm6, ymm6, ymm11
        vpaddd        ymm0, ymm0, ymm5
        vpxor         ymm15, ymm15, ymm0
        vpshufb       ymm15, ymm15, ymm10
        vpaddd        ymm1, ymm1, ymm6
        vpxor         ymm12, ymm12, ymm1
        vpshufb       ymm12, ymm12, ymm10
        vpaddd        ymm8, ymm8, ymm15

// Poly1305 block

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

        vpxor         ymm5, ymm5, ymm8
        vpslld        ymm11, ymm5, 7
        vpsrld        ymm5, ymm5, 25
        vpor          ymm5, ymm5, ymm11
        vmovdqu       ymm11, [rsp+0x200]
        vpaddd        ymm9, ymm9, ymm12
        vpxor         ymm6, ymm6, ymm9
        vpslld        ymm10, ymm6, 7
        vpsrld        ymm6, ymm6, 25
        vpor          ymm6, ymm6, ymm10
        vmovdqu       [rsp+0x280], ymm8
        vmovdqu       [rsp+0x2a0], ymm9
        vmovdqu       ymm8, [rsp+0x240]
        vmovdqu       ymm9, [rsp+0x260]
        vpaddd        ymm2, ymm2, ymm7
        vpxor         ymm13, ymm13, ymm2
        vpshufb       ymm13, ymm13, ymm11
        vpaddd        ymm3, ymm3, ymm4
        vpxor         ymm14, ymm14, ymm3
        vpshufb       ymm14, ymm14, ymm11
        vpaddd        ymm8, ymm8, ymm13
        vpxor         ymm7, ymm7, ymm8
        vpslld        ymm10, ymm7, 12
        vpsrld        ymm7, ymm7, 20
        vpor          ymm7, ymm7, ymm10
        vmovdqu       ymm10, [rsp+0x220]
        vpaddd        ymm9, ymm9, ymm14
        vpxor         ymm4, ymm4, ymm9
        vpslld        ymm11, ymm4, 12
        vpsrld        ymm4, ymm4, 20
        vpor          ymm4, ymm4, ymm11
        vpaddd        ymm2, ymm2, ymm7
        vpxor         ymm13, ymm13, ymm2
        vpshufb       ymm13, ymm13, ymm10
        vpaddd        ymm3, ymm3, ymm4
        vpxor         ymm14, ymm14, ymm3
        vpshufb       ymm14, ymm14, ymm10
        vpaddd        ymm8, ymm8, ymm13
        vpxor         ymm7, ymm7, ymm8
        vpslld        ymm11, ymm7, 7
        vpsrld        ymm7, ymm7, 25
        vpor          ymm7, ymm7, ymm11
        vmovdqu       ymm11, [rsp+0x200]
        vpaddd        ymm9, ymm9, ymm14
        vpxor         ymm4, ymm4, ymm9
        vpslld        ymm10, ymm4, 7
        vpsrld        ymm4, ymm4, 25
        vpor          ymm4, ymm4, ymm10

// Poly1305 block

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

        sub           r15d, 1
        jnz           Lchacha20_poly1305_8block_xor_hash_loop

// Store the Poly1305 accumulator

        mov     rax, [rsp+0x2c0]
        mov     [rax], h0
        mov     [rax+8], h1
        mov     [rax+16], h2

// Words 0-7: add the input state, transpose, XOR and store bytes 0-31

        vpaddd        ymm0, ymm0, [rsp+0x0]
        vpaddd        ymm1, ymm1, [rsp+0x20]
        vpaddd        ymm2, ymm2, [rsp+0x40]
        vpaddd        ymm3, ymm3, [rsp+0x60]
        vpaddd        ymm4, ymm4, [rsp+0x80]
        vpaddd        ymm5, ymm5, [rsp+0xa0]
        vpaddd        ymm6, ymm6, [rsp+0xc0]
        vpaddd        ymm7, ymm7, [rsp+0xe0]
        vpshufd       ymm10, ymm1, 0xb1
        vpblendd      ymm10, ymm0, ymm10, 0xaa
        vpshufd       ymm11, ymm0, 0xb1
        vpblendd      ymm11, ymm11, ymm1, 0xaa
        vpshufd       ymm0, ymm3, 0xb1
        vpblendd      ymm0, ymm2, ymm0, 0xaa
        vpshufd       ymm1, ymm2, 0xb1
        vpblendd      ymm1, ymm1, ymm3, 0xaa
        vpunpcklqdq   ymm2, ymm10, ymm0
        vpunpckhqdq   ymm3, ymm10, ymm0
        vpunpcklqdq   ymm10, ymm11, ymm1
        vpunpckhqdq   ymm0, ymm11, ymm1
        vpshufd       ymm11, ymm5, 0xb1
        vpblendd      ymm11, ymm4, ymm11, 0xaa
        vpshufd       ymm1, ymm4, 0xb1
        vpblendd      ymm1, ymm1, ymm5, 0xaa
        vpshufd       ymm4, ymm7, 0xb1
        vpblendd      ymm4, ymm6, ymm4, 0xaa
        vpshufd       ymm5, ymm6, 0xb1
        vpblendd      ymm5, ymm5, ymm7, 0xaa
        vpunpcklqdq   ymm6, ymm11, ymm4
        vpunpckhqdq   ymm7, ymm11, ymm4
        vpunpcklqdq   ymm11, ymm1, ymm5
        vpunpckhqdq   ymm4, ymm1, ymm5
        vmovdqu       xmm1, [rsi+0x0]
        vinserti128   ymm1, ymm1, [rsi+0x100], 1
        vpxor         ymm1, ymm1, ymm2
        vmovdqu       [rdi+0x0], xmm1
        vextracti128  [rdi+0x100], ymm1, 1
        vmovdqu       xmm5, [rsi+0x10]
        vinserti128   ymm5, ymm5, [rsi+0x110], 1
        vpxor         ymm5, ymm5, ymm6
        vmovdqu       [rdi+0x10], xmm5
        vextracti128  [rdi+0x110], ymm5, 1
        vmovdqu       xmm1, [rsi+0x40]
        vinserti128   ymm1, ymm1, [rsi+0x140], 1
        vpxor         ymm1, ymm1, ymm10
        vmovdqu       [rdi+0x40], xmm1
        vextracti128  [rdi+0x140], ymm1, 1
        vmovdqu       xmm5, [rsi+0x50]
        vinserti128   ymm5, ymm5, [rsi+0x150], 1
        vpxor         ymm5, ymm5, ymm11
        vmovdqu       [rdi+0x50], xmm5
        vextracti128  [rdi+0x150], ymm5, 1
        vmovdqu       xmm1, [rsi+0x80]
        vinserti128   ymm1, ymm1, [rsi+0x180], 1
        vpxor         ymm1, ymm1, ymm3
        vmovdqu       [rdi+0x80], xmm1
        vextracti128  [rdi+0x180], ymm1, 1
        vmovdqu       xmm5, [rsi+0x90]
        vinserti128   ymm5, ymm5, [rsi+0x190], 1
        vpxor         ymm5, ymm5, ymm7
        vmovdqu       [rdi+0x90], xmm5
        vextracti128  [rdi+0x190], ymm5, 1
        vmovdqu       xmm1, [rsi+0xc0]
        vinserti128   ymm1, ymm1, [rsi+0x1c0], 1
        vpxor         ymm1, ymm1, ymm0
        vmovdqu       [rdi+0xc0], xmm1
        vextracti128  [rdi+0x1c0], ymm1, 1
        vmovdqu       xmm5, [rsi+0xd0]
        vinserti128   ymm5, ymm5, [rsi+0x1d0], 1
        vpxor         ymm5, ymm5, ymm4
        vmovdqu       [rdi+0xd0], xmm5
        vextracti128  [rdi+0x1d0], ymm5, 1

// Words 8-15: add the input state, transpose, XOR and store bytes 32-63

        vmovdqu       ymm10, [rsp+0x280]
        vmovdqu       ymm11, [rsp+0x2a0]
        vpaddd        ymm8, ymm8, [rsp+0x100]
        vpaddd        ymm9, ymm9, [rsp+0x120]
        vpaddd        ymm10, ymm10, [rsp+0x140]
        vpaddd        ymm11, ymm11, [rsp+0x160]
        vpaddd        ymm12, ymm12, [rsp+0x180]
        vpaddd        ymm13, ymm13, [rsp+0x1a0]
        vpaddd        ymm14, ymm14, [rsp+0x1c0]
        vpaddd        ymm15, ymm15, [rsp+0x1e0]
        vpshufd       ymm0, ymm9, 0xb1
        vpblendd      ymm0, ymm8, ymm0, 0xaa
        vpshufd       ymm1, ymm8, 0xb1
        vpblendd      ymm1, ymm1, ymm9, 0xaa
        vpshufd       ymm8, ymm11, 0xb1
        vpblendd      ymm8, ymm10, ymm8, 0xaa
        vpshufd       ymm9, ymm10, 0xb1
        vpblendd      ymm9, ymm9, ymm11, 0xaa
        vpunpcklqdq   ymm10, ymm0, ymm8
        vpunpckhqdq   ymm11, ymm0, ymm8
        vpunpcklqdq   ymm0, ymm1, ymm9
        vpunpckhqdq   ymm8, ymm1, ymm9
        vpshufd       ymm1, ymm13, 0xb1
        vpblendd      ymm1, ymm12, ymm1, 0xaa
        vpshufd       ymm9, ymm12, 0xb1
        vpblendd      ymm9, ymm9, ymm13, 0xaa
        vpshufd       ymm12, ymm15, 0xb1
        vpblendd      ymm12, ymm14, ymm12, 0xaa
        vpshufd       ymm13, ymm14, 0xb1
        vpblendd      ymm13, ymm13, ymm15, 0xaa
        vpunpcklqdq   ymm14, ymm1, ymm12
        vpunpckhqdq   ymm15, ymm1, ymm12
        vpunpcklqdq   ymm1, ymm9, ymm13
        vpunpckhqdq   ymm12, ymm9, ymm13
        vmovdqu       xmm2, [rsi+0x20]
        vinserti128   ymm2, ymm2, [rsi+0x120], 1
        vpxor         ymm2, ymm2, ymm10
        vmovdqu       [rdi+0x20], xmm2
        vextracti128  [rdi+0x120], ymm2, 1
        vmovdqu       xmm3, [rsi+0x30]
        vinserti128   ymm3, ymm3, [rsi+0x130], 1
        vpxor         ymm3, ymm3, ymm14
        vmovdqu       [rdi+0x30], xmm3
        vextracti128  [rdi+0x130], ymm3, 1
        vmovdqu       xmm2, [rsi+0x60]
        vinserti128   ymm2, ymm2, [rsi+0x160], 1
        vpxor         ymm2, ymm2, ymm0
        vmovdqu       [rdi+0x60], xmm2
        vextracti128  [rdi+0x160], ymm2, 1
        vmovdqu       xmm3, [rsi+0x70]
        vinserti128   ymm3, ymm3, [rsi+0x170], 1
        vpxor         ymm3, ymm3, ymm1
        vmovdqu       [rdi+0x70], xmm3
        vextracti128  [rdi+0x170], ymm3, 1
        vmovdqu       xmm2, [rsi+0xa0]
        vinserti128   ymm2, ymm2, [rsi+0x1a0], 1
        vpxor         ymm2, ymm2, ymm11
        vmovdqu       [rdi+0xa0], xmm2
        vextracti128  [rdi+0x1a0], ymm2, 1
        vmovdqu       xmm3, [rsi+0xb0]
        vinserti128   ymm3, ymm3, [rsi+0x1b0], 1
        vpxor         ymm3, ymm3, ymm15
        vmovdqu       [rdi+0xb0], xmm3
        vextracti128  [rdi+0x1b0], ymm3, 1
        vmovdqu       xmm2, [rsi+0xe0]
        vinserti128   ymm2, ymm2, [rsi+0x1e0], 1
        vpxor         ymm2, ymm2, ymm8
        vmovdqu       [rdi+0xe0], xmm2
        vextracti128  [rdi+0x1e0], ymm2, 1
        vmovdqu       xmm3, [rsi+0xf0]
        vinserti128   ymm3, ymm3, [rsi+0x1f0], 1
        vpxor         ymm3, ymm3, ymm12
        vmovdqu       [rdi+0xf0], xmm3
        vextracti128  [rdi+0x1f0], ymm3, 1

        vzeroupper
        CFI_INC_RSP(0x2c8)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)

#if WINDOWS_ABI
        CFI_STACKLOADU(xmm6,0)
        CFI_STACKLOADU(xmm7,16)
        CFI_STACKLOADU(xmm8,32)
        CFI_STACKLOADU(xmm9,48)
        CFI_STACKLOADU(xmm10,64)
        CFI_STACKLOADU(xmm11,80)
        CFI_STACKLOADU(xmm12,96)
        CFI_STACKLOADU(xmm13,112)
        CFI_STACKLOADU(xmm14,128)
        CFI_STACKLOADU(xmm15,144)
        CFI_STACKLOAD(rdi,160)
        CFI_STACKLOAD(rsi,168)
        CFI_INC_RSP(176)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(chacha20_poly1305_8block_xor_hash)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
