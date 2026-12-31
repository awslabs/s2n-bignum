// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Compress ML-KEM polynomial coefficients to 10 bits each
// Inputs a[256] (signed 16-bit words), data[32] (bytes); output r[320] (bytes)
//
// Each coefficient a[i], assumed to satisfy 0 <= a[i] < 3329, is mapped
// to round(2^10 * a[i] / 3329) mod 2^10 (Compress_10 in FIPS 203) and
// the 10-bit results are packed little-endian into r[320].
//
// The data argument must point to a 32-byte aligned copy of the 32-byte
// constant table mlk_compress_d10_data from mlkem-native
// (mlkem/src/native/x86_64/src/compress_consts.c), also given as
// "mlkem_compress_d10_data_x86" in tests/test.c.
//
// extern void mlkem_compress_d10_x86(uint8_t r[static 320],const int16_t a[static 256],const uint8_t data[static 32]);
//
// Standard x86-64 ABI: RDI = r, RSI = a, RDX = data
// Microsoft x64 ABI:   RCX = r, RDX = a, R8 = data
//
// Derived from mlkem_poly_compress_d10_avx2_asm.S in mlkem-native
// (commit 5bf5679d, mlkem/src/native/x86_64/src).
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

.intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_compress_d10_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_compress_d10_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_compress_d10_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_compress_d10_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(96)
        CFI_STACKSAVEU(xmm6,0)
        CFI_STACKSAVEU(xmm7,16)
        CFI_STACKSAVEU(xmm8,32)
        CFI_STACKSAVEU(xmm9,48)
        CFI_STACKSAVEU(xmm10,64)
        CFI_STACKSAVE(rdi,80)
        CFI_STACKSAVE(rsi,88)
        mov rdi, rcx
        mov rsi, rdx
        mov rdx, r8
#endif

 mov eax,0x4ebf4ebf
 vmovd xmm0,eax
 vpbroadcastd ymm0,xmm0
 vpsllw ymm1,ymm0,0x3
 mov eax,0xf000f
 vmovd xmm2,eax
 vpbroadcastd ymm2,xmm2
 mov eax,0x10001000
 vmovd xmm3,eax
 vpbroadcastd ymm3,xmm3
 mov eax,0x3ff03ff
 vmovd xmm4,eax
 vpbroadcastd ymm4,xmm4
 movabs rax,0x400000104000001
 vmovq xmm5,rax
 vpbroadcastq ymm5,xmm5
 mov eax,0xc
 vmovq xmm6,rax
 vpbroadcastq ymm6,xmm6
 vmovdqa ymm7,[rdx]
 vmovdqa ymm8,[rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [rdi],xmm8
 vmovd [16+rdi],xmm9
 vmovdqa ymm8,[32+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [20+rdi],xmm8
 vmovd [36+rdi],xmm9
 vmovdqa ymm8,[64+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [40+rdi],xmm8
 vmovd [56+rdi],xmm9
 vmovdqa ymm8,[96+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [60+rdi],xmm8
 vmovd [76+rdi],xmm9
 vmovdqa ymm8,[128+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [80+rdi],xmm8
 vmovd [96+rdi],xmm9
 vmovdqa ymm8,[160+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [100+rdi],xmm8
 vmovd [116+rdi],xmm9
 vmovdqa ymm8,[192+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [120+rdi],xmm8
 vmovd [136+rdi],xmm9
 vmovdqa ymm8,[224+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [140+rdi],xmm8
 vmovd [156+rdi],xmm9
 vmovdqa ymm8,[256+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [160+rdi],xmm8
 vmovd [176+rdi],xmm9
 vmovdqa ymm8,[288+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [180+rdi],xmm8
 vmovd [196+rdi],xmm9
 vmovdqa ymm8,[320+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [200+rdi],xmm8
 vmovd [216+rdi],xmm9
 vmovdqa ymm8,[352+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [220+rdi],xmm8
 vmovd [236+rdi],xmm9
 vmovdqa ymm8,[384+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [240+rdi],xmm8
 vmovd [256+rdi],xmm9
 vmovdqa ymm8,[416+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [260+rdi],xmm8
 vmovd [276+rdi],xmm9
 vmovdqa ymm8,[448+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [280+rdi],xmm8
 vmovd [296+rdi],xmm9
 vmovdqa ymm8,[480+rsi]
 vpmullw ymm9,ymm8,ymm1
 vpaddw ymm10,ymm8,ymm2
 vpsllw ymm8,ymm8,0x3
 vpmulhw ymm8,ymm8,ymm0
 vpsubw ymm10,ymm9,ymm10
 vpandn ymm9,ymm9,ymm10
 vpsrlw ymm9,ymm9,0xf
 vpsubw ymm8,ymm8,ymm9
 vpmulhrsw ymm8,ymm8,ymm3
 vpand ymm8,ymm8,ymm4
 vpmaddwd ymm8,ymm8,ymm5
 vpsllvd ymm8,ymm8,ymm6
 vpsrlq ymm8,ymm8,0xc
 vpshufb ymm8,ymm8,ymm7
 vextracti128 xmm9,ymm8,0x1
 vpblendw xmm8,xmm8,xmm9,0xe0
 vmovdqu [300+rdi],xmm8
 vmovd [316+rdi],xmm9

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(xmm6,0)
        CFI_STACKLOADU(xmm7,16)
        CFI_STACKLOADU(xmm8,32)
        CFI_STACKLOADU(xmm9,48)
        CFI_STACKLOADU(xmm10,64)
        CFI_STACKLOAD(rdi,80)
        CFI_STACKLOAD(rsi,88)
        CFI_INC_RSP(96)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d10_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
