// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Compress ML-KEM polynomial coefficients to 5 bits each
// Inputs a[256] (signed 16-bit words), data[32] (bytes); output r[160] (bytes)
//
// Each coefficient a[i], assumed to satisfy 0 <= a[i] < 3329, is mapped
// to round(2^5 * a[i] / 3329) mod 2^5 (Compress_5 in FIPS 203) and
// the 5-bit results are packed little-endian into r[160].
//
// The data argument must point to a 32-byte aligned copy of the 32-byte
// constant table mlk_compress_d5_data from mlkem-native
// (mlkem/src/native/x86_64/src/compress_consts.c), also given as
// "mlkem_compress_d5_data_x86" in tests/test.c.
//
// extern void mlkem_compress_d5_x86(uint8_t r[static 160],const int16_t a[static 256],const uint8_t data[static 32]);
//
// Standard x86-64 ABI: RDI = r, RSI = a, RDX = data
// Microsoft x64 ABI:   RCX = r, RDX = a, R8 = data
//
// Derived from mlkem_poly_compress_d5_avx2_asm.S in mlkem-native
// (commit 5bf5679d, mlkem/src/native/x86_64/src).
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

.intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_compress_d5_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_compress_d5_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_compress_d5_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_compress_d5_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(64)
        CFI_STACKSAVEU(xmm6,0)
        CFI_STACKSAVEU(xmm7,16)
        CFI_STACKSAVEU(xmm8,32)
        CFI_STACKSAVE(rdi,48)
        CFI_STACKSAVE(rsi,56)
        mov rdi, rcx
        mov rsi, rdx
        mov rdx, r8
#endif

 mov eax,0x4ebf4ebf
 vmovd xmm0,eax
 vpbroadcastd ymm0,xmm0
 mov eax,0x4000400
 vmovd xmm1,eax
 vpbroadcastd ymm1,xmm1
 mov eax,0x1f001f
 vmovd xmm2,eax
 vpbroadcastd ymm2,xmm2
 mov eax,0x20012001
 vmovd xmm3,eax
 vpbroadcastd ymm3,xmm3
 mov eax,0x4000001
 vmovd xmm4,eax
 vpbroadcastd ymm4,xmm4
 mov eax,0xc
 vmovq xmm5,rax
 vpbroadcastq ymm5,xmm5
 vmovdqa ymm6,[rdx]
 vmovdqa ymm7,[rsi]
 vmovdqa ymm8,[32+rsi]
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm7,ymm7,ymm3
 vpmaddwd ymm7,ymm7,ymm4
 vpsllvd ymm7,ymm7,ymm5
 vpsrlvq ymm7,ymm7,ymm5
 vpshufb ymm7,ymm7,ymm6
 vextracti128 xmm8,ymm7,0x1
 vpblendvb xmm7,xmm7,xmm8,xmm6
 vmovdqu [rdi],xmm7
 vmovd [16+rdi],xmm8
 vmovdqa ymm7,[64+rsi]
 vmovdqa ymm8,[96+rsi]
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm7,ymm7,ymm3
 vpmaddwd ymm7,ymm7,ymm4
 vpsllvd ymm7,ymm7,ymm5
 vpsrlvq ymm7,ymm7,ymm5
 vpshufb ymm7,ymm7,ymm6
 vextracti128 xmm8,ymm7,0x1
 vpblendvb xmm7,xmm7,xmm8,xmm6
 vmovdqu [20+rdi],xmm7
 vmovd [36+rdi],xmm8
 vmovdqa ymm7,[128+rsi]
 vmovdqa ymm8,[160+rsi]
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm7,ymm7,ymm3
 vpmaddwd ymm7,ymm7,ymm4
 vpsllvd ymm7,ymm7,ymm5
 vpsrlvq ymm7,ymm7,ymm5
 vpshufb ymm7,ymm7,ymm6
 vextracti128 xmm8,ymm7,0x1
 vpblendvb xmm7,xmm7,xmm8,xmm6
 vmovdqu [40+rdi],xmm7
 vmovd [56+rdi],xmm8
 vmovdqa ymm7,[192+rsi]
 vmovdqa ymm8,[224+rsi]
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm7,ymm7,ymm3
 vpmaddwd ymm7,ymm7,ymm4
 vpsllvd ymm7,ymm7,ymm5
 vpsrlvq ymm7,ymm7,ymm5
 vpshufb ymm7,ymm7,ymm6
 vextracti128 xmm8,ymm7,0x1
 vpblendvb xmm7,xmm7,xmm8,xmm6
 vmovdqu [60+rdi],xmm7
 vmovd [76+rdi],xmm8
 vmovdqa ymm7,[256+rsi]
 vmovdqa ymm8,[288+rsi]
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm7,ymm7,ymm3
 vpmaddwd ymm7,ymm7,ymm4
 vpsllvd ymm7,ymm7,ymm5
 vpsrlvq ymm7,ymm7,ymm5
 vpshufb ymm7,ymm7,ymm6
 vextracti128 xmm8,ymm7,0x1
 vpblendvb xmm7,xmm7,xmm8,xmm6
 vmovdqu [80+rdi],xmm7
 vmovd [96+rdi],xmm8
 vmovdqa ymm7,[320+rsi]
 vmovdqa ymm8,[352+rsi]
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm7,ymm7,ymm3
 vpmaddwd ymm7,ymm7,ymm4
 vpsllvd ymm7,ymm7,ymm5
 vpsrlvq ymm7,ymm7,ymm5
 vpshufb ymm7,ymm7,ymm6
 vextracti128 xmm8,ymm7,0x1
 vpblendvb xmm7,xmm7,xmm8,xmm6
 vmovdqu [100+rdi],xmm7
 vmovd [116+rdi],xmm8
 vmovdqa ymm7,[384+rsi]
 vmovdqa ymm8,[416+rsi]
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm7,ymm7,ymm3
 vpmaddwd ymm7,ymm7,ymm4
 vpsllvd ymm7,ymm7,ymm5
 vpsrlvq ymm7,ymm7,ymm5
 vpshufb ymm7,ymm7,ymm6
 vextracti128 xmm8,ymm7,0x1
 vpblendvb xmm7,xmm7,xmm8,xmm6
 vmovdqu [120+rdi],xmm7
 vmovd [136+rdi],xmm8
 vmovdqa ymm7,[448+rsi]
 vmovdqa ymm8,[480+rsi]
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm7,ymm7,ymm3
 vpmaddwd ymm7,ymm7,ymm4
 vpsllvd ymm7,ymm7,ymm5
 vpsrlvq ymm7,ymm7,ymm5
 vpshufb ymm7,ymm7,ymm6
 vextracti128 xmm8,ymm7,0x1
 vpblendvb xmm7,xmm7,xmm8,xmm6
 vmovdqu [140+rdi],xmm7
 vmovd [156+rdi],xmm8

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(xmm6,0)
        CFI_STACKLOADU(xmm7,16)
        CFI_STACKLOADU(xmm8,32)
        CFI_STACKLOAD(rdi,48)
        CFI_STACKLOAD(rsi,56)
        CFI_INC_RSP(64)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d5_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
