// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Decompress ML-KEM polynomial coefficients from 5 bits each
// Inputs a[160] (bytes), data[96] (bytes); output r[256] (signed 16-bit words)
//
// The 5-bit fields x packed little-endian in a[160] are each mapped to
// round(3329 * x / 2^5) (Decompress_5 in FIPS 203), giving
// coefficients r[i] with 0 <= r[i] < 3329.
//
// The data argument must point to a 32-byte aligned copy of the 96-byte
// constant table mlk_decompress_d5_data from mlkem-native
// (mlkem/src/native/x86_64/src/compress_consts.c), also given as
// "mlkem_decompress_d5_data_x86" in tests/test.c.
//
// extern void mlkem_decompress_d5_x86(int16_t r[static 256],const uint8_t a[static 160],const uint8_t data[static 96]);
//
// Standard x86-64 ABI: RDI = r, RSI = a, RDX = data
// Microsoft x64 ABI:   RCX = r, RDX = a, R8 = data
//
// Derived from mlkem_poly_decompress_d5_avx2_asm.S in mlkem-native
// (commit 5bf5679d, mlkem/src/native/x86_64/src).
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

.intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_decompress_d5_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_decompress_d5_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_decompress_d5_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_decompress_d5_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov rdi, rcx
        mov rsi, rdx
        mov rdx, r8
#endif

 mov eax,0xd010d01
 vmovd xmm0,eax
 vpbroadcastd ymm0,xmm0
 vmovdqa ymm1,[rdx]
 vmovdqa ymm2,[32+rdx]
 vmovdqa ymm3,[64+rdx]
 vmovq xmm4,[rsi]
 vpinsrw xmm4,xmm4,[8+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [rdi],ymm4
 vmovq xmm4,[10+rsi]
 vpinsrw xmm4,xmm4,[18+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [32+rdi],ymm4
 vmovq xmm4,[20+rsi]
 vpinsrw xmm4,xmm4,[28+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [64+rdi],ymm4
 vmovq xmm4,[30+rsi]
 vpinsrw xmm4,xmm4,[38+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [96+rdi],ymm4
 vmovq xmm4,[40+rsi]
 vpinsrw xmm4,xmm4,[48+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [128+rdi],ymm4
 vmovq xmm4,[50+rsi]
 vpinsrw xmm4,xmm4,[58+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [160+rdi],ymm4
 vmovq xmm4,[60+rsi]
 vpinsrw xmm4,xmm4,[68+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [192+rdi],ymm4
 vmovq xmm4,[70+rsi]
 vpinsrw xmm4,xmm4,[78+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [224+rdi],ymm4
 vmovq xmm4,[80+rsi]
 vpinsrw xmm4,xmm4,[88+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [256+rdi],ymm4
 vmovq xmm4,[90+rsi]
 vpinsrw xmm4,xmm4,[98+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [288+rdi],ymm4
 vmovq xmm4,[100+rsi]
 vpinsrw xmm4,xmm4,[108+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [320+rdi],ymm4
 vmovq xmm4,[110+rsi]
 vpinsrw xmm4,xmm4,[118+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [352+rdi],ymm4
 vmovq xmm4,[120+rsi]
 vpinsrw xmm4,xmm4,[128+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [384+rdi],ymm4
 vmovq xmm4,[130+rsi]
 vpinsrw xmm4,xmm4,[138+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [416+rdi],ymm4
 vmovq xmm4,[140+rsi]
 vpinsrw xmm4,xmm4,[148+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [448+rdi],ymm4
 vmovq xmm4,[150+rsi]
 vpinsrw xmm4,xmm4,[158+rsi],0x4
 vinserti128 ymm4,ymm4,xmm4,0x1
 vpshufb ymm4,ymm4,ymm1
 vpand ymm4,ymm4,ymm2
 vpmullw ymm4,ymm4,ymm3
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [480+rdi],ymm4

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d5_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
