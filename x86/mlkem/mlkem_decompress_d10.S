// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Decompress ML-KEM polynomial coefficients from 10 bits each
// Inputs a[320] (bytes), data[32] (bytes); output r[256] (signed 16-bit words)
//
// The 10-bit fields x packed little-endian in a[320] are each mapped to
// round(3329 * x / 2^10) (Decompress_10 in FIPS 203), giving
// coefficients r[i] with 0 <= r[i] < 3329.
//
// The data argument must point to a 32-byte aligned copy of the 32-byte
// constant table mlk_decompress_d10_data from mlkem-native
// (mlkem/src/native/x86_64/src/compress_consts.c), also given as
// "mlkem_decompress_d10_data_x86" in tests/test.c.
//
// extern void mlkem_decompress_d10_x86(int16_t r[static 256],const uint8_t a[static 320],const uint8_t data[static 32]);
//
// Standard x86-64 ABI: RDI = r, RSI = a, RDX = data
// Microsoft x64 ABI:   RCX = r, RDX = a, R8 = data
//
// Derived from mlkem_poly_decompress_d10_avx2_asm.S in mlkem-native
// (commit 5bf5679d, mlkem/src/native/x86_64/src).
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

.intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_decompress_d10_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_decompress_d10_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_decompress_d10_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_decompress_d10_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov rdi, rcx
        mov rsi, rdx
        mov rdx, r8
#endif

 mov eax,0xd013404
 vmovd xmm0,eax
 vpbroadcastd ymm0,xmm0
 mov eax,0x4
 vmovq xmm1,rax
 vpbroadcastq ymm1,xmm1
 mov eax,0x7fe01ff8
 vmovd xmm2,eax
 vpbroadcastd ymm2,xmm2
 vmovdqa ymm3,[rdx]
 vmovdqu xmm4,[rsi]
 vmovd xmm5,[16+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [rdi],ymm4
 vmovdqu xmm4,[20+rsi]
 vmovd xmm5,[36+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [32+rdi],ymm4
 vmovdqu xmm4,[40+rsi]
 vmovd xmm5,[56+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [64+rdi],ymm4
 vmovdqu xmm4,[60+rsi]
 vmovd xmm5,[76+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [96+rdi],ymm4
 vmovdqu xmm4,[80+rsi]
 vmovd xmm5,[96+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [128+rdi],ymm4
 vmovdqu xmm4,[100+rsi]
 vmovd xmm5,[116+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [160+rdi],ymm4
 vmovdqu xmm4,[120+rsi]
 vmovd xmm5,[136+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [192+rdi],ymm4
 vmovdqu xmm4,[140+rsi]
 vmovd xmm5,[156+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [224+rdi],ymm4
 vmovdqu xmm4,[160+rsi]
 vmovd xmm5,[176+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [256+rdi],ymm4
 vmovdqu xmm4,[180+rsi]
 vmovd xmm5,[196+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [288+rdi],ymm4
 vmovdqu xmm4,[200+rsi]
 vmovd xmm5,[216+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [320+rdi],ymm4
 vmovdqu xmm4,[220+rsi]
 vmovd xmm5,[236+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [352+rdi],ymm4
 vmovdqu xmm4,[240+rsi]
 vmovd xmm5,[256+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [384+rdi],ymm4
 vmovdqu xmm4,[260+rsi]
 vmovd xmm5,[276+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [416+rdi],ymm4
 vmovdqu xmm4,[280+rsi]
 vmovd xmm5,[296+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
 vpmulhrsw ymm4,ymm4,ymm0
 vmovdqu [448+rdi],ymm4
 vmovdqu xmm4,[300+rsi]
 vmovd xmm5,[316+rsi]
 vinserti128 ymm4,ymm4,xmm5,0x1
 vpermq ymm4,ymm4,0x94
 vpshufb ymm4,ymm4,ymm3
 vpsllvd ymm4,ymm4,ymm1
 vpsrlw ymm4,ymm4,0x1
 vpand ymm4,ymm4,ymm2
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

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d10_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
