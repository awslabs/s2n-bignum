// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Compress ML-KEM polynomial coefficients to 4 bits each
// Inputs a[256] (signed 16-bit words), data[32] (bytes); output r[128] (bytes)
//
// Each coefficient a[i], assumed to satisfy 0 <= a[i] < 3329, is mapped
// to round(2^4 * a[i] / 3329) mod 2^4 (Compress_4 in FIPS 203) and
// the 4-bit results are packed little-endian into r[128].
//
// The data argument must point to a 32-byte aligned copy of the 32-byte
// constant table mlk_compress_d4_data from mlkem-native
// (mlkem/src/native/x86_64/src/compress_consts.c), also given as
// "mlkem_compress_d4_data_x86" in tests/test.c.
//
// extern void mlkem_compress_d4_x86(uint8_t r[static 128],const int16_t a[static 256],const uint8_t data[static 32]);
//
// Standard x86-64 ABI: RDI = r, RSI = a, RDX = data
// Microsoft x64 ABI:   RCX = r, RDX = a, R8 = data
//
// Derived from mlkem_poly_compress_d4_avx2_asm.S in mlkem-native
// (commit 5bf5679d, mlkem/src/native/x86_64/src).
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

.intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_compress_d4_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_compress_d4_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_compress_d4_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_compress_d4_x86):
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
 mov eax,0x2000200
 vmovd xmm1,eax
 vpbroadcastd ymm1,xmm1
 mov eax,0xf000f
 vmovd xmm2,eax
 vpbroadcastd ymm2,xmm2
 mov eax,0x10011001
 vmovd xmm3,eax
 vpbroadcastd ymm3,xmm3
 vmovdqa ymm4,[rdx]
 vmovdqa ymm5,[rsi]
 vmovdqa ymm6,[32+rsi]
 vmovdqa ymm7,[64+rsi]
 vmovdqa ymm8,[96+rsi]
 vpmulhw ymm5,ymm5,ymm0
 vpmulhw ymm6,ymm6,ymm0
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm5,ymm5,ymm1
 vpmulhrsw ymm6,ymm6,ymm1
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm5,ymm5,ymm2
 vpand ymm6,ymm6,ymm2
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm5,ymm5,ymm6
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm5,ymm5,ymm3
 vpmaddubsw ymm7,ymm7,ymm3
 vpackuswb ymm5,ymm5,ymm7
 vpermd ymm5,ymm4,ymm5
 vmovdqu [rdi],ymm5
 vmovdqa ymm5,[128+rsi]
 vmovdqa ymm6,[160+rsi]
 vmovdqa ymm7,[192+rsi]
 vmovdqa ymm8,[224+rsi]
 vpmulhw ymm5,ymm5,ymm0
 vpmulhw ymm6,ymm6,ymm0
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm5,ymm5,ymm1
 vpmulhrsw ymm6,ymm6,ymm1
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm5,ymm5,ymm2
 vpand ymm6,ymm6,ymm2
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm5,ymm5,ymm6
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm5,ymm5,ymm3
 vpmaddubsw ymm7,ymm7,ymm3
 vpackuswb ymm5,ymm5,ymm7
 vpermd ymm5,ymm4,ymm5
 vmovdqu [32+rdi],ymm5
 vmovdqa ymm5,[256+rsi]
 vmovdqa ymm6,[288+rsi]
 vmovdqa ymm7,[320+rsi]
 vmovdqa ymm8,[352+rsi]
 vpmulhw ymm5,ymm5,ymm0
 vpmulhw ymm6,ymm6,ymm0
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm5,ymm5,ymm1
 vpmulhrsw ymm6,ymm6,ymm1
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm5,ymm5,ymm2
 vpand ymm6,ymm6,ymm2
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm5,ymm5,ymm6
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm5,ymm5,ymm3
 vpmaddubsw ymm7,ymm7,ymm3
 vpackuswb ymm5,ymm5,ymm7
 vpermd ymm5,ymm4,ymm5
 vmovdqu [64+rdi],ymm5
 vmovdqa ymm5,[384+rsi]
 vmovdqa ymm6,[416+rsi]
 vmovdqa ymm7,[448+rsi]
 vmovdqa ymm8,[480+rsi]
 vpmulhw ymm5,ymm5,ymm0
 vpmulhw ymm6,ymm6,ymm0
 vpmulhw ymm7,ymm7,ymm0
 vpmulhw ymm8,ymm8,ymm0
 vpmulhrsw ymm5,ymm5,ymm1
 vpmulhrsw ymm6,ymm6,ymm1
 vpmulhrsw ymm7,ymm7,ymm1
 vpmulhrsw ymm8,ymm8,ymm1
 vpand ymm5,ymm5,ymm2
 vpand ymm6,ymm6,ymm2
 vpand ymm7,ymm7,ymm2
 vpand ymm8,ymm8,ymm2
 vpackuswb ymm5,ymm5,ymm6
 vpackuswb ymm7,ymm7,ymm8
 vpmaddubsw ymm5,ymm5,ymm3
 vpmaddubsw ymm7,ymm7,ymm3
 vpackuswb ymm5,ymm5,ymm7
 vpermd ymm5,ymm4,ymm5
 vmovdqu [96+rdi],ymm5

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

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d4_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
