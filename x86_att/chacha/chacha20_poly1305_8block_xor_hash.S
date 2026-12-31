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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(chacha20_poly1305_8block_xor_hash)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(chacha20_poly1305_8block_xor_hash)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(chacha20_poly1305_8block_xor_hash)
        .text

// Poly1305 registers, as in poly1305_blocks

#define h0 %r8
#define h1 %r9
#define h2 %r10
#define r0 %r11
#define r1 %r12
#define s1 %r13
#define d1 %rbp
#define e1 %r14
#define e2 %rbx
#define m %rcx

        .balign 4

// The eight blocks are computed side by side: %ymm register i holds word i of
// the state of all eight blocks, with block j in lane j, except that words
// 8-11 are two at a time in %ymm8 and %ymm9 with the other two in the stack
// frame, which frees %ymm10 and %ymm11 as temporaries. Each step of the double
// round does two quarter rounds together. Rotations by 12 and 7 are a shift
// pair and an OR, and by 16 and 8 vpshufb byte permutations whose mask sits
// in %ymm10 or %ymm11, reloaded from the stack frame into whichever of the two
// the shifts have just finished with. The constants are written to the stack
// frame with immediate stores and broadcast back, which keeps the setup off
// the shuffle port. At the end the input state is added back, then each
// group of four state vectors is transposed into rows of 16 bytes, two blocks
// per vector (blocks j and j+4), and each row is XORed with the input 16
// bytes at a time.
//
// The ChaCha20 part is chacha20_8block_xor, except that the double round
// counter is in %r15. The Poly1305 part is the loop body of poly1305_blocks
// with m in %rcx, done twice before the double rounds and three times in each
// of the ten double rounds, between thirds of its vector code. The st pointer
// is kept in the stack frame at 0x2c0.
//
// Stack frame (relative to %rsp after the allocation):
//   0x000-0x1ff  the 16 input state vectors
//   0x200-0x21f  vpshufb mask for a rotation by 16 in each 32-bit lane
//   0x220-0x23f  vpshufb mask for a rotation by 8 in each 32-bit lane
//   0x240-0x2bf  the current words 8-11 not held in %ymm8 and %ymm9
//   0x2c0-0x2c7  the st pointer

S2N_BN_SYMBOL(chacha20_poly1305_8block_xor_hash):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(176)
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVEU(%xmm10,64)
        CFI_STACKSAVEU(%xmm11,80)
        CFI_STACKSAVEU(%xmm12,96)
        CFI_STACKSAVEU(%xmm13,112)
        CFI_STACKSAVEU(%xmm14,128)
        CFI_STACKSAVEU(%xmm15,144)
        CFI_STACKSAVE(%rdi,160)
        CFI_STACKSAVE(%rsi,168)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        movq    %r9, %rcx
        movq    216(%rsp), %r8
        movq    224(%rsp), %r9
#endif

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(0x2c8)
        movq    %r8, 0x2c0(%rsp)

// Initial state: constants, key, block counters and nonce

        movl          $0x61707865, %eax
        movl          %eax, 0x0(%rsp)
        vpbroadcastd   0x0(%rsp), %ymm0
        movl          $0x3320646e, %eax
        movl          %eax, 0x20(%rsp)
        vpbroadcastd   0x20(%rsp), %ymm1
        movl          $0x79622d32, %eax
        movl          %eax, 0x40(%rsp)
        vpbroadcastd   0x40(%rsp), %ymm2
        movl          $0x6b206574, %eax
        movl          %eax, 0x60(%rsp)
        vpbroadcastd   0x60(%rsp), %ymm3
        vpbroadcastd  0(%rdx), %ymm4
        vpbroadcastd  4(%rdx), %ymm5
        vpbroadcastd  8(%rdx), %ymm6
        vpbroadcastd  12(%rdx), %ymm7
        vpbroadcastd  16(%rdx), %ymm8
        vpbroadcastd  20(%rdx), %ymm9
        vpbroadcastd  24(%rdx), %ymm10
        vpbroadcastd  28(%rdx), %ymm11
        vpbroadcastd  0(%rcx), %ymm12
        vpbroadcastd  4(%rcx), %ymm13
        vpbroadcastd  8(%rcx), %ymm14
        vpbroadcastd  12(%rcx), %ymm15

// Save the input state; words 10 and 11 also to their working slots

        vmovdqu       %ymm0, 0x0(%rsp)
        vmovdqu       %ymm1, 0x20(%rsp)
        vmovdqu       %ymm2, 0x40(%rsp)
        vmovdqu       %ymm3, 0x60(%rsp)
        vmovdqu       %ymm4, 0x80(%rsp)
        vmovdqu       %ymm5, 0xa0(%rsp)
        vmovdqu       %ymm6, 0xc0(%rsp)
        vmovdqu       %ymm7, 0xe0(%rsp)
        vmovdqu       %ymm8, 0x100(%rsp)
        vmovdqu       %ymm9, 0x120(%rsp)
        vmovdqu       %ymm10, 0x140(%rsp)
        vmovdqu       %ymm11, 0x160(%rsp)
        vmovdqu       %ymm13, 0x1a0(%rsp)
        vmovdqu       %ymm14, 0x1c0(%rsp)
        vmovdqu       %ymm15, 0x1e0(%rsp)
        vmovdqu       %ymm10, 0x280(%rsp)
        vmovdqu       %ymm11, 0x2a0(%rsp)

// Add the lane numbers 0-7 to the block counters; the rotation masks

        movq          $0x0706050403020100, %rax
        movq          %rax,  0x180(%rsp)
        vpmovzxbd      0x180(%rsp), %ymm10
        vpaddd        %ymm10, %ymm12, %ymm12
        vmovdqu       %ymm12, 0x180(%rsp)
        movq          $0x605040702010003, %rax
        movq          %rax,  0x220(%rsp)
        movq          $0xe0d0c0f0a09080b, %rax
        movq          %rax,  0x228(%rsp)
        vpbroadcastq   0x220(%rsp), %ymm10
        vpbroadcastq   0x228(%rsp), %ymm11
        vpblendd      $0xcc, %ymm11, %ymm10, %ymm10
        vmovdqu       %ymm10, 0x220(%rsp)
        movq          $0x504070601000302, %rax
        movq          %rax,  0x200(%rsp)
        movq          $0xd0c0f0e09080b0a, %rax
        movq          %rax,  0x208(%rsp)
        vpbroadcastq   0x200(%rsp), %ymm11
        vpbroadcastq   0x208(%rsp), %ymm10
        vpblendd      $0xcc, %ymm10, %ymm11, %ymm11
        vmovdqu       %ymm11, 0x200(%rsp)

// Poly1305 state, then the first two blocks

        movq    %r8, %rax
        movq    %r9, m
        movq    (%rax), h0
        movq    8(%rax), h1
        movq    16(%rax), h2
        movq    24(%rax), r0
        movq    32(%rax), r1
        movq    r1, s1
        shrq    $2, s1
        addq    r1, s1

// h := h + m_i + 2^128

        addq    (m), h0
        adcq    8(m), h1
        adcq    $1, h2

// [e2,d1+e1,h0] := h0 * r0 + h1 * s1
//                  + 2^64 * (h0 * r1 + h1 * r0 + h2 * s1)
//                  + 2^128 * h2 * r0

        movq    r1, %rax
        mulq    h0
        movq    %rax, e1
        movq    %rdx, e2

        movq    r0, %rax
        mulq    h0
        movq    %rax, h0
        movq    %rdx, d1

        movq    r0, %rax
        mulq    h1
        addq    %rax, e1
        adcq    %rdx, e2

        movq    s1, %rax
        mulq    h1
        addq    %rax, h0
        adcq    %rdx, d1

        movq    h2, %rax
        imulq   s1, %rax
        imulq   r0, h2
        addq    %rax, e1
        adcq    h2, e2

        movq    d1, h1
        addq    e1, h1
        adcq    $0, e2

// Fold the part of e2 at and above 2^130 back in as 5 * (e2 / 4)

        movq    e2, h2
        andq    $3, h2
        shrq    $2, e2
        leaq    (e2,e2,4), %rax
        addq    %rax, h0
        adcq    $0, h1
        adcq    $0, h2

        addq    $16, m

// h := h + m_i + 2^128

        addq    (m), h0
        adcq    8(m), h1
        adcq    $1, h2

// [e2,d1+e1,h0] := h0 * r0 + h1 * s1
//                  + 2^64 * (h0 * r1 + h1 * r0 + h2 * s1)
//                  + 2^128 * h2 * r0

        movq    r1, %rax
        mulq    h0
        movq    %rax, e1
        movq    %rdx, e2

        movq    r0, %rax
        mulq    h0
        movq    %rax, h0
        movq    %rdx, d1

        movq    r0, %rax
        mulq    h1
        addq    %rax, e1
        adcq    %rdx, e2

        movq    s1, %rax
        mulq    h1
        addq    %rax, h0
        adcq    %rdx, d1

        movq    h2, %rax
        imulq   s1, %rax
        imulq   r0, h2
        addq    %rax, e1
        adcq    h2, e2

        movq    d1, h1
        addq    e1, h1
        adcq    $0, e2

// Fold the part of e2 at and above 2^130 back in as 5 * (e2 / 4)

        movq    e2, h2
        andq    $3, h2
        shrq    $2, e2
        leaq    (e2,e2,4), %rax
        addq    %rax, h0
        adcq    $0, h1
        adcq    $0, h2

        addq    $16, m

// Ten double rounds, each with three Poly1305 blocks

        movl          $10, %r15d
Lchacha20_poly1305_8block_xor_hash_loop:

// Column round, words 8 and 9 in %ymm8 and %ymm9 then words 10 and 11

        vpaddd        %ymm4, %ymm0, %ymm0
        vpxor         %ymm0, %ymm12, %ymm12
        vpshufb       %ymm11, %ymm12, %ymm12
        vpaddd        %ymm5, %ymm1, %ymm1
        vpxor         %ymm1, %ymm13, %ymm13
        vpshufb       %ymm11, %ymm13, %ymm13
        vpaddd        %ymm12, %ymm8, %ymm8
        vpxor         %ymm8, %ymm4, %ymm4
        vpslld        $12, %ymm4, %ymm10
        vpsrld        $20, %ymm4, %ymm4
        vpor          %ymm10, %ymm4, %ymm4
        vmovdqu       0x220(%rsp), %ymm10
        vpaddd        %ymm13, %ymm9, %ymm9
        vpxor         %ymm9, %ymm5, %ymm5
        vpslld        $12, %ymm5, %ymm11
        vpsrld        $20, %ymm5, %ymm5
        vpor          %ymm11, %ymm5, %ymm5
        vpaddd        %ymm4, %ymm0, %ymm0
        vpxor         %ymm0, %ymm12, %ymm12
        vpshufb       %ymm10, %ymm12, %ymm12
        vpaddd        %ymm5, %ymm1, %ymm1
        vpxor         %ymm1, %ymm13, %ymm13
        vpshufb       %ymm10, %ymm13, %ymm13
        vpaddd        %ymm12, %ymm8, %ymm8
        vpxor         %ymm8, %ymm4, %ymm4
        vpslld        $7, %ymm4, %ymm11
        vpsrld        $25, %ymm4, %ymm4
        vpor          %ymm11, %ymm4, %ymm4
        vmovdqu       0x200(%rsp), %ymm11
        vpaddd        %ymm13, %ymm9, %ymm9
        vpxor         %ymm9, %ymm5, %ymm5
        vpslld        $7, %ymm5, %ymm10
        vpsrld        $25, %ymm5, %ymm5
        vpor          %ymm10, %ymm5, %ymm5
        vmovdqu       %ymm8, 0x240(%rsp)
        vmovdqu       %ymm9, 0x260(%rsp)
        vmovdqu       0x280(%rsp), %ymm8
        vmovdqu       0x2a0(%rsp), %ymm9
        vpaddd        %ymm6, %ymm2, %ymm2
        vpxor         %ymm2, %ymm14, %ymm14
        vpshufb       %ymm11, %ymm14, %ymm14
        vpaddd        %ymm7, %ymm3, %ymm3
        vpxor         %ymm3, %ymm15, %ymm15
        vpshufb       %ymm11, %ymm15, %ymm15
        vpaddd        %ymm14, %ymm8, %ymm8
        vpxor         %ymm8, %ymm6, %ymm6
        vpslld        $12, %ymm6, %ymm10
        vpsrld        $20, %ymm6, %ymm6

// Poly1305 block

// h := h + m_i + 2^128

        addq    (m), h0
        adcq    8(m), h1
        adcq    $1, h2

// [e2,d1+e1,h0] := h0 * r0 + h1 * s1
//                  + 2^64 * (h0 * r1 + h1 * r0 + h2 * s1)
//                  + 2^128 * h2 * r0

        movq    r1, %rax
        mulq    h0
        movq    %rax, e1
        movq    %rdx, e2

        movq    r0, %rax
        mulq    h0
        movq    %rax, h0
        movq    %rdx, d1

        movq    r0, %rax
        mulq    h1
        addq    %rax, e1
        adcq    %rdx, e2

        movq    s1, %rax
        mulq    h1
        addq    %rax, h0
        adcq    %rdx, d1

        movq    h2, %rax
        imulq   s1, %rax
        imulq   r0, h2
        addq    %rax, e1
        adcq    h2, e2

        movq    d1, h1
        addq    e1, h1
        adcq    $0, e2

// Fold the part of e2 at and above 2^130 back in as 5 * (e2 / 4)

        movq    e2, h2
        andq    $3, h2
        shrq    $2, e2
        leaq    (e2,e2,4), %rax
        addq    %rax, h0
        adcq    $0, h1
        adcq    $0, h2

        addq    $16, m

        vpor          %ymm10, %ymm6, %ymm6
        vmovdqu       0x220(%rsp), %ymm10
        vpaddd        %ymm15, %ymm9, %ymm9
        vpxor         %ymm9, %ymm7, %ymm7
        vpslld        $12, %ymm7, %ymm11
        vpsrld        $20, %ymm7, %ymm7
        vpor          %ymm11, %ymm7, %ymm7
        vpaddd        %ymm6, %ymm2, %ymm2
        vpxor         %ymm2, %ymm14, %ymm14
        vpshufb       %ymm10, %ymm14, %ymm14
        vpaddd        %ymm7, %ymm3, %ymm3
        vpxor         %ymm3, %ymm15, %ymm15
        vpshufb       %ymm10, %ymm15, %ymm15
        vpaddd        %ymm14, %ymm8, %ymm8
        vpxor         %ymm8, %ymm6, %ymm6
        vpslld        $7, %ymm6, %ymm11
        vpsrld        $25, %ymm6, %ymm6
        vpor          %ymm11, %ymm6, %ymm6
        vmovdqu       0x200(%rsp), %ymm11
        vpaddd        %ymm15, %ymm9, %ymm9
        vpxor         %ymm9, %ymm7, %ymm7
        vpslld        $7, %ymm7, %ymm10
        vpsrld        $25, %ymm7, %ymm7
        vpor          %ymm10, %ymm7, %ymm7

// Diagonal round, words 10 and 11 in %ymm8 and %ymm9 then words 8 and 9

        vpaddd        %ymm5, %ymm0, %ymm0
        vpxor         %ymm0, %ymm15, %ymm15
        vpshufb       %ymm11, %ymm15, %ymm15
        vpaddd        %ymm6, %ymm1, %ymm1
        vpxor         %ymm1, %ymm12, %ymm12
        vpshufb       %ymm11, %ymm12, %ymm12
        vpaddd        %ymm15, %ymm8, %ymm8
        vpxor         %ymm8, %ymm5, %ymm5
        vpslld        $12, %ymm5, %ymm10
        vpsrld        $20, %ymm5, %ymm5
        vpor          %ymm10, %ymm5, %ymm5
        vmovdqu       0x220(%rsp), %ymm10
        vpaddd        %ymm12, %ymm9, %ymm9
        vpxor         %ymm9, %ymm6, %ymm6
        vpslld        $12, %ymm6, %ymm11
        vpsrld        $20, %ymm6, %ymm6
        vpor          %ymm11, %ymm6, %ymm6
        vpaddd        %ymm5, %ymm0, %ymm0
        vpxor         %ymm0, %ymm15, %ymm15
        vpshufb       %ymm10, %ymm15, %ymm15
        vpaddd        %ymm6, %ymm1, %ymm1
        vpxor         %ymm1, %ymm12, %ymm12
        vpshufb       %ymm10, %ymm12, %ymm12
        vpaddd        %ymm15, %ymm8, %ymm8

// Poly1305 block

// h := h + m_i + 2^128

        addq    (m), h0
        adcq    8(m), h1
        adcq    $1, h2

// [e2,d1+e1,h0] := h0 * r0 + h1 * s1
//                  + 2^64 * (h0 * r1 + h1 * r0 + h2 * s1)
//                  + 2^128 * h2 * r0

        movq    r1, %rax
        mulq    h0
        movq    %rax, e1
        movq    %rdx, e2

        movq    r0, %rax
        mulq    h0
        movq    %rax, h0
        movq    %rdx, d1

        movq    r0, %rax
        mulq    h1
        addq    %rax, e1
        adcq    %rdx, e2

        movq    s1, %rax
        mulq    h1
        addq    %rax, h0
        adcq    %rdx, d1

        movq    h2, %rax
        imulq   s1, %rax
        imulq   r0, h2
        addq    %rax, e1
        adcq    h2, e2

        movq    d1, h1
        addq    e1, h1
        adcq    $0, e2

// Fold the part of e2 at and above 2^130 back in as 5 * (e2 / 4)

        movq    e2, h2
        andq    $3, h2
        shrq    $2, e2
        leaq    (e2,e2,4), %rax
        addq    %rax, h0
        adcq    $0, h1
        adcq    $0, h2

        addq    $16, m

        vpxor         %ymm8, %ymm5, %ymm5
        vpslld        $7, %ymm5, %ymm11
        vpsrld        $25, %ymm5, %ymm5
        vpor          %ymm11, %ymm5, %ymm5
        vmovdqu       0x200(%rsp), %ymm11
        vpaddd        %ymm12, %ymm9, %ymm9
        vpxor         %ymm9, %ymm6, %ymm6
        vpslld        $7, %ymm6, %ymm10
        vpsrld        $25, %ymm6, %ymm6
        vpor          %ymm10, %ymm6, %ymm6
        vmovdqu       %ymm8, 0x280(%rsp)
        vmovdqu       %ymm9, 0x2a0(%rsp)
        vmovdqu       0x240(%rsp), %ymm8
        vmovdqu       0x260(%rsp), %ymm9
        vpaddd        %ymm7, %ymm2, %ymm2
        vpxor         %ymm2, %ymm13, %ymm13
        vpshufb       %ymm11, %ymm13, %ymm13
        vpaddd        %ymm4, %ymm3, %ymm3
        vpxor         %ymm3, %ymm14, %ymm14
        vpshufb       %ymm11, %ymm14, %ymm14
        vpaddd        %ymm13, %ymm8, %ymm8
        vpxor         %ymm8, %ymm7, %ymm7
        vpslld        $12, %ymm7, %ymm10
        vpsrld        $20, %ymm7, %ymm7
        vpor          %ymm10, %ymm7, %ymm7
        vmovdqu       0x220(%rsp), %ymm10
        vpaddd        %ymm14, %ymm9, %ymm9
        vpxor         %ymm9, %ymm4, %ymm4
        vpslld        $12, %ymm4, %ymm11
        vpsrld        $20, %ymm4, %ymm4
        vpor          %ymm11, %ymm4, %ymm4
        vpaddd        %ymm7, %ymm2, %ymm2
        vpxor         %ymm2, %ymm13, %ymm13
        vpshufb       %ymm10, %ymm13, %ymm13
        vpaddd        %ymm4, %ymm3, %ymm3
        vpxor         %ymm3, %ymm14, %ymm14
        vpshufb       %ymm10, %ymm14, %ymm14
        vpaddd        %ymm13, %ymm8, %ymm8
        vpxor         %ymm8, %ymm7, %ymm7
        vpslld        $7, %ymm7, %ymm11
        vpsrld        $25, %ymm7, %ymm7
        vpor          %ymm11, %ymm7, %ymm7
        vmovdqu       0x200(%rsp), %ymm11
        vpaddd        %ymm14, %ymm9, %ymm9
        vpxor         %ymm9, %ymm4, %ymm4
        vpslld        $7, %ymm4, %ymm10
        vpsrld        $25, %ymm4, %ymm4
        vpor          %ymm10, %ymm4, %ymm4

// Poly1305 block

// h := h + m_i + 2^128

        addq    (m), h0
        adcq    8(m), h1
        adcq    $1, h2

// [e2,d1+e1,h0] := h0 * r0 + h1 * s1
//                  + 2^64 * (h0 * r1 + h1 * r0 + h2 * s1)
//                  + 2^128 * h2 * r0

        movq    r1, %rax
        mulq    h0
        movq    %rax, e1
        movq    %rdx, e2

        movq    r0, %rax
        mulq    h0
        movq    %rax, h0
        movq    %rdx, d1

        movq    r0, %rax
        mulq    h1
        addq    %rax, e1
        adcq    %rdx, e2

        movq    s1, %rax
        mulq    h1
        addq    %rax, h0
        adcq    %rdx, d1

        movq    h2, %rax
        imulq   s1, %rax
        imulq   r0, h2
        addq    %rax, e1
        adcq    h2, e2

        movq    d1, h1
        addq    e1, h1
        adcq    $0, e2

// Fold the part of e2 at and above 2^130 back in as 5 * (e2 / 4)

        movq    e2, h2
        andq    $3, h2
        shrq    $2, e2
        leaq    (e2,e2,4), %rax
        addq    %rax, h0
        adcq    $0, h1
        adcq    $0, h2

        addq    $16, m

        subl          $1, %r15d
        jnz           Lchacha20_poly1305_8block_xor_hash_loop

// Store the Poly1305 accumulator

        movq    0x2c0(%rsp), %rax
        movq    h0, (%rax)
        movq    h1, 8(%rax)
        movq    h2, 16(%rax)

// Words 0-7: add the input state, transpose, XOR and store bytes 0-31

        vpaddd        0x0(%rsp), %ymm0, %ymm0
        vpaddd        0x20(%rsp), %ymm1, %ymm1
        vpaddd        0x40(%rsp), %ymm2, %ymm2
        vpaddd        0x60(%rsp), %ymm3, %ymm3
        vpaddd        0x80(%rsp), %ymm4, %ymm4
        vpaddd        0xa0(%rsp), %ymm5, %ymm5
        vpaddd        0xc0(%rsp), %ymm6, %ymm6
        vpaddd        0xe0(%rsp), %ymm7, %ymm7
        vpshufd       $0xb1, %ymm1, %ymm10
        vpblendd      $0xaa, %ymm10, %ymm0, %ymm10
        vpshufd       $0xb1, %ymm0, %ymm11
        vpblendd      $0xaa, %ymm1, %ymm11, %ymm11
        vpshufd       $0xb1, %ymm3, %ymm0
        vpblendd      $0xaa, %ymm0, %ymm2, %ymm0
        vpshufd       $0xb1, %ymm2, %ymm1
        vpblendd      $0xaa, %ymm3, %ymm1, %ymm1
        vpunpcklqdq   %ymm0, %ymm10, %ymm2
        vpunpckhqdq   %ymm0, %ymm10, %ymm3
        vpunpcklqdq   %ymm1, %ymm11, %ymm10
        vpunpckhqdq   %ymm1, %ymm11, %ymm0
        vpshufd       $0xb1, %ymm5, %ymm11
        vpblendd      $0xaa, %ymm11, %ymm4, %ymm11
        vpshufd       $0xb1, %ymm4, %ymm1
        vpblendd      $0xaa, %ymm5, %ymm1, %ymm1
        vpshufd       $0xb1, %ymm7, %ymm4
        vpblendd      $0xaa, %ymm4, %ymm6, %ymm4
        vpshufd       $0xb1, %ymm6, %ymm5
        vpblendd      $0xaa, %ymm7, %ymm5, %ymm5
        vpunpcklqdq   %ymm4, %ymm11, %ymm6
        vpunpckhqdq   %ymm4, %ymm11, %ymm7
        vpunpcklqdq   %ymm5, %ymm1, %ymm11
        vpunpckhqdq   %ymm5, %ymm1, %ymm4
        vmovdqu       0x0(%rsi), %xmm1
        vinserti128   $1, 0x100(%rsi), %ymm1, %ymm1
        vpxor         %ymm2, %ymm1, %ymm1
        vmovdqu       %xmm1, 0x0(%rdi)
        vextracti128  $1, %ymm1, 0x100(%rdi)
        vmovdqu       0x10(%rsi), %xmm5
        vinserti128   $1, 0x110(%rsi), %ymm5, %ymm5
        vpxor         %ymm6, %ymm5, %ymm5
        vmovdqu       %xmm5, 0x10(%rdi)
        vextracti128  $1, %ymm5, 0x110(%rdi)
        vmovdqu       0x40(%rsi), %xmm1
        vinserti128   $1, 0x140(%rsi), %ymm1, %ymm1
        vpxor         %ymm10, %ymm1, %ymm1
        vmovdqu       %xmm1, 0x40(%rdi)
        vextracti128  $1, %ymm1, 0x140(%rdi)
        vmovdqu       0x50(%rsi), %xmm5
        vinserti128   $1, 0x150(%rsi), %ymm5, %ymm5
        vpxor         %ymm11, %ymm5, %ymm5
        vmovdqu       %xmm5, 0x50(%rdi)
        vextracti128  $1, %ymm5, 0x150(%rdi)
        vmovdqu       0x80(%rsi), %xmm1
        vinserti128   $1, 0x180(%rsi), %ymm1, %ymm1
        vpxor         %ymm3, %ymm1, %ymm1
        vmovdqu       %xmm1, 0x80(%rdi)
        vextracti128  $1, %ymm1, 0x180(%rdi)
        vmovdqu       0x90(%rsi), %xmm5
        vinserti128   $1, 0x190(%rsi), %ymm5, %ymm5
        vpxor         %ymm7, %ymm5, %ymm5
        vmovdqu       %xmm5, 0x90(%rdi)
        vextracti128  $1, %ymm5, 0x190(%rdi)
        vmovdqu       0xc0(%rsi), %xmm1
        vinserti128   $1, 0x1c0(%rsi), %ymm1, %ymm1
        vpxor         %ymm0, %ymm1, %ymm1
        vmovdqu       %xmm1, 0xc0(%rdi)
        vextracti128  $1, %ymm1, 0x1c0(%rdi)
        vmovdqu       0xd0(%rsi), %xmm5
        vinserti128   $1, 0x1d0(%rsi), %ymm5, %ymm5
        vpxor         %ymm4, %ymm5, %ymm5
        vmovdqu       %xmm5, 0xd0(%rdi)
        vextracti128  $1, %ymm5, 0x1d0(%rdi)

// Words 8-15: add the input state, transpose, XOR and store bytes 32-63

        vmovdqu       0x280(%rsp), %ymm10
        vmovdqu       0x2a0(%rsp), %ymm11
        vpaddd        0x100(%rsp), %ymm8, %ymm8
        vpaddd        0x120(%rsp), %ymm9, %ymm9
        vpaddd        0x140(%rsp), %ymm10, %ymm10
        vpaddd        0x160(%rsp), %ymm11, %ymm11
        vpaddd        0x180(%rsp), %ymm12, %ymm12
        vpaddd        0x1a0(%rsp), %ymm13, %ymm13
        vpaddd        0x1c0(%rsp), %ymm14, %ymm14
        vpaddd        0x1e0(%rsp), %ymm15, %ymm15
        vpshufd       $0xb1, %ymm9, %ymm0
        vpblendd      $0xaa, %ymm0, %ymm8, %ymm0
        vpshufd       $0xb1, %ymm8, %ymm1
        vpblendd      $0xaa, %ymm9, %ymm1, %ymm1
        vpshufd       $0xb1, %ymm11, %ymm8
        vpblendd      $0xaa, %ymm8, %ymm10, %ymm8
        vpshufd       $0xb1, %ymm10, %ymm9
        vpblendd      $0xaa, %ymm11, %ymm9, %ymm9
        vpunpcklqdq   %ymm8, %ymm0, %ymm10
        vpunpckhqdq   %ymm8, %ymm0, %ymm11
        vpunpcklqdq   %ymm9, %ymm1, %ymm0
        vpunpckhqdq   %ymm9, %ymm1, %ymm8
        vpshufd       $0xb1, %ymm13, %ymm1
        vpblendd      $0xaa, %ymm1, %ymm12, %ymm1
        vpshufd       $0xb1, %ymm12, %ymm9
        vpblendd      $0xaa, %ymm13, %ymm9, %ymm9
        vpshufd       $0xb1, %ymm15, %ymm12
        vpblendd      $0xaa, %ymm12, %ymm14, %ymm12
        vpshufd       $0xb1, %ymm14, %ymm13
        vpblendd      $0xaa, %ymm15, %ymm13, %ymm13
        vpunpcklqdq   %ymm12, %ymm1, %ymm14
        vpunpckhqdq   %ymm12, %ymm1, %ymm15
        vpunpcklqdq   %ymm13, %ymm9, %ymm1
        vpunpckhqdq   %ymm13, %ymm9, %ymm12
        vmovdqu       0x20(%rsi), %xmm2
        vinserti128   $1, 0x120(%rsi), %ymm2, %ymm2
        vpxor         %ymm10, %ymm2, %ymm2
        vmovdqu       %xmm2, 0x20(%rdi)
        vextracti128  $1, %ymm2, 0x120(%rdi)
        vmovdqu       0x30(%rsi), %xmm3
        vinserti128   $1, 0x130(%rsi), %ymm3, %ymm3
        vpxor         %ymm14, %ymm3, %ymm3
        vmovdqu       %xmm3, 0x30(%rdi)
        vextracti128  $1, %ymm3, 0x130(%rdi)
        vmovdqu       0x60(%rsi), %xmm2
        vinserti128   $1, 0x160(%rsi), %ymm2, %ymm2
        vpxor         %ymm0, %ymm2, %ymm2
        vmovdqu       %xmm2, 0x60(%rdi)
        vextracti128  $1, %ymm2, 0x160(%rdi)
        vmovdqu       0x70(%rsi), %xmm3
        vinserti128   $1, 0x170(%rsi), %ymm3, %ymm3
        vpxor         %ymm1, %ymm3, %ymm3
        vmovdqu       %xmm3, 0x70(%rdi)
        vextracti128  $1, %ymm3, 0x170(%rdi)
        vmovdqu       0xa0(%rsi), %xmm2
        vinserti128   $1, 0x1a0(%rsi), %ymm2, %ymm2
        vpxor         %ymm11, %ymm2, %ymm2
        vmovdqu       %xmm2, 0xa0(%rdi)
        vextracti128  $1, %ymm2, 0x1a0(%rdi)
        vmovdqu       0xb0(%rsi), %xmm3
        vinserti128   $1, 0x1b0(%rsi), %ymm3, %ymm3
        vpxor         %ymm15, %ymm3, %ymm3
        vmovdqu       %xmm3, 0xb0(%rdi)
        vextracti128  $1, %ymm3, 0x1b0(%rdi)
        vmovdqu       0xe0(%rsi), %xmm2
        vinserti128   $1, 0x1e0(%rsi), %ymm2, %ymm2
        vpxor         %ymm8, %ymm2, %ymm2
        vmovdqu       %xmm2, 0xe0(%rdi)
        vextracti128  $1, %ymm2, 0x1e0(%rdi)
        vmovdqu       0xf0(%rsi), %xmm3
        vinserti128   $1, 0x1f0(%rsi), %ymm3, %ymm3
        vpxor         %ymm12, %ymm3, %ymm3
        vmovdqu       %xmm3, 0xf0(%rdi)
        vextracti128  $1, %ymm3, 0x1f0(%rdi)

        vzeroupper
        CFI_INC_RSP(0x2c8)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)

#if WINDOWS_ABI
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOADU(%xmm10,64)
        CFI_STACKLOADU(%xmm11,80)
        CFI_STACKLOADU(%xmm12,96)
        CFI_STACKLOADU(%xmm13,112)
        CFI_STACKLOADU(%xmm14,128)
        CFI_STACKLOADU(%xmm15,144)
        CFI_STACKLOAD(%rdi,160)
        CFI_STACKLOAD(%rsi,168)
        CFI_INC_RSP(176)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(chacha20_poly1305_8block_xor_hash)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
