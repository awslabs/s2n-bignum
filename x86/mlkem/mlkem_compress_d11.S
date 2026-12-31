// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Compress ML-KEM polynomial coefficients to 11 bits each
// Inputs a[256] (signed 16-bit words), data[64] (bytes); output r[352] (bytes)
//
// Each coefficient a[i], assumed to satisfy 0 <= a[i] < 3329, is mapped
// to round(2^11 * a[i] / 3329) mod 2^11 (Compress_11 in FIPS 203) and
// the 11-bit results are packed little-endian into r[352].
//
// The data argument must point to a 32-byte aligned copy of the 64-byte
// constant table mlk_compress_d11_data from mlkem-native
// (mlkem/src/native/x86_64/src/compress_consts.c), also given as
// "mlkem_compress_d11_data_x86" in tests/test.c.
//
// extern void mlkem_compress_d11_x86(uint8_t r[static 352],const int16_t a[static 256],const uint8_t data[static 64]);
//
// Standard x86-64 ABI: RDI = r, RSI = a, RDX = data
// Microsoft x64 ABI:   RCX = r, RDX = a, R8 = data
//
// Derived from mlkem_poly_compress_d11_avx2_asm.S in mlkem-native
// (commit 5bf5679d, mlkem/src/native/x86_64/src).
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

.intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_compress_d11_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_compress_d11_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_compress_d11_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_compress_d11_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(112)
        CFI_STACKSAVEU(xmm6,0)
        CFI_STACKSAVEU(xmm7,16)
        CFI_STACKSAVEU(xmm8,32)
        CFI_STACKSAVEU(xmm9,48)
        CFI_STACKSAVEU(xmm10,64)
        CFI_STACKSAVEU(xmm11,80)
        CFI_STACKSAVE(rdi,96)
        CFI_STACKSAVE(rsi,104)
        mov rdi, rcx
        mov rsi, rdx
        mov rdx, r8
#endif

 mov eax,0x4ebf4ebf
 vmovd xmm0,eax
 vpbroadcastd ymm0,xmm0
 vpsllw ymm1,ymm0,0x3
 mov eax,0x240024
 vmovd xmm2,eax
 vpbroadcastd ymm2,xmm2
 mov eax,0x20002000
 vmovd xmm3,eax
 vpbroadcastd ymm3,xmm3
 mov eax,0x7ff07ff
 vmovd xmm4,eax
 vpbroadcastd ymm4,xmm4
 movabs rax,0x800000108000001
 vmovq xmm5,rax
 vpbroadcastq ymm5,xmm5
 mov eax,0xa
 vmovq xmm6,rax
 vpbroadcastq ymm6,xmm6
 vmovdqa ymm7,[rdx]
 vmovdqa ymm8,[32+rdx]
 vmovdqa ymm9,[rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [rdi],xmm9
 vmovd [16+rdi],xmm10
 vpextrw [20+rdi],xmm10,0x2
 vmovdqa ymm9,[32+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [22+rdi],xmm9
 vmovd [38+rdi],xmm10
 vpextrw [42+rdi],xmm10,0x2
 vmovdqa ymm9,[64+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [44+rdi],xmm9
 vmovd [60+rdi],xmm10
 vpextrw [64+rdi],xmm10,0x2
 vmovdqa ymm9,[96+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [66+rdi],xmm9
 vmovd [82+rdi],xmm10
 vpextrw [86+rdi],xmm10,0x2
 vmovdqa ymm9,[128+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [88+rdi],xmm9
 vmovd [104+rdi],xmm10
 vpextrw [108+rdi],xmm10,0x2
 vmovdqa ymm9,[160+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [110+rdi],xmm9
 vmovd [126+rdi],xmm10
 vpextrw [130+rdi],xmm10,0x2
 vmovdqa ymm9,[192+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [132+rdi],xmm9
 vmovd [148+rdi],xmm10
 vpextrw [152+rdi],xmm10,0x2
 vmovdqa ymm9,[224+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [154+rdi],xmm9
 vmovd [170+rdi],xmm10
 vpextrw [174+rdi],xmm10,0x2
 vmovdqa ymm9,[256+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [176+rdi],xmm9
 vmovd [192+rdi],xmm10
 vpextrw [196+rdi],xmm10,0x2
 vmovdqa ymm9,[288+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [198+rdi],xmm9
 vmovd [214+rdi],xmm10
 vpextrw [218+rdi],xmm10,0x2
 vmovdqa ymm9,[320+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [220+rdi],xmm9
 vmovd [236+rdi],xmm10
 vpextrw [240+rdi],xmm10,0x2
 vmovdqa ymm9,[352+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [242+rdi],xmm9
 vmovd [258+rdi],xmm10
 vpextrw [262+rdi],xmm10,0x2
 vmovdqa ymm9,[384+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [264+rdi],xmm9
 vmovd [280+rdi],xmm10
 vpextrw [284+rdi],xmm10,0x2
 vmovdqa ymm9,[416+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [286+rdi],xmm9
 vmovd [302+rdi],xmm10
 vpextrw [306+rdi],xmm10,0x2
 vmovdqa ymm9,[448+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [308+rdi],xmm9
 vmovd [324+rdi],xmm10
 vpextrw [328+rdi],xmm10,0x2
 vmovdqa ymm9,[480+rsi]
 vpmullw ymm10,ymm9,ymm1
 vpaddw ymm11,ymm9,ymm2
 vpsllw ymm9,ymm9,0x3
 vpmulhw ymm9,ymm9,ymm0
 vpsubw ymm11,ymm10,ymm11
 vpandn ymm10,ymm10,ymm11
 vpsrlw ymm10,ymm10,0xf
 vpsubw ymm9,ymm9,ymm10
 vpmulhrsw ymm9,ymm9,ymm3
 vpand ymm9,ymm9,ymm4
 vpmaddwd ymm9,ymm9,ymm5
 vpsllvd ymm9,ymm9,ymm6
 vpsrldq ymm10,ymm9,0x8
 vpsrlvq ymm9,ymm9,ymm7
 vpsllq ymm10,ymm10,0x22
 vpaddq ymm9,ymm9,ymm10
 vpshufb ymm9,ymm9,ymm8
 vextracti128 xmm10,ymm9,0x1
 vpblendvb xmm9,xmm9,xmm10,xmm8
 vmovdqu [330+rdi],xmm9
 vmovd [346+rdi],xmm10
 vpextrw [350+rdi],xmm10,0x2

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(xmm6,0)
        CFI_STACKLOADU(xmm7,16)
        CFI_STACKLOADU(xmm8,32)
        CFI_STACKLOADU(xmm9,48)
        CFI_STACKLOADU(xmm10,64)
        CFI_STACKLOADU(xmm11,80)
        CFI_STACKLOAD(rdi,96)
        CFI_STACKLOAD(rsi,104)
        CFI_INC_RSP(112)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d11_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
