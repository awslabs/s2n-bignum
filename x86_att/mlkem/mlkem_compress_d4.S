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

#include "_internal_s2n_bignum_x86_att.h"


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
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVE(%rdi,48)
        CFI_STACKSAVE(%rsi,56)
        mov %rcx, %rdi
        mov %rdx, %rsi
        mov %r8, %rdx
#endif

 mov $0x4ebf4ebf, %eax
 vmovd %eax, %xmm0
 vpbroadcastd %xmm0, %ymm0
 mov $0x2000200, %eax
 vmovd %eax, %xmm1
 vpbroadcastd %xmm1, %ymm1
 mov $0xf000f, %eax
 vmovd %eax, %xmm2
 vpbroadcastd %xmm2, %ymm2
 mov $0x10011001, %eax
 vmovd %eax, %xmm3
 vpbroadcastd %xmm3, %ymm3
 vmovdqa (%rdx), %ymm4
 vmovdqa (%rsi), %ymm5
 vmovdqa 32(%rsi), %ymm6
 vmovdqa 64(%rsi), %ymm7
 vmovdqa 96(%rsi), %ymm8
 vpmulhw %ymm0, %ymm5, %ymm5
 vpmulhw %ymm0, %ymm6, %ymm6
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm5, %ymm5
 vpmulhrsw %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm5, %ymm5
 vpand %ymm2, %ymm6, %ymm6
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm6, %ymm5, %ymm5
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm5, %ymm5
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpackuswb %ymm7, %ymm5, %ymm5
 vpermd %ymm5, %ymm4, %ymm5
 vmovdqu %ymm5, (%rdi)
 vmovdqa 128(%rsi), %ymm5
 vmovdqa 160(%rsi), %ymm6
 vmovdqa 192(%rsi), %ymm7
 vmovdqa 224(%rsi), %ymm8
 vpmulhw %ymm0, %ymm5, %ymm5
 vpmulhw %ymm0, %ymm6, %ymm6
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm5, %ymm5
 vpmulhrsw %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm5, %ymm5
 vpand %ymm2, %ymm6, %ymm6
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm6, %ymm5, %ymm5
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm5, %ymm5
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpackuswb %ymm7, %ymm5, %ymm5
 vpermd %ymm5, %ymm4, %ymm5
 vmovdqu %ymm5, 32(%rdi)
 vmovdqa 256(%rsi), %ymm5
 vmovdqa 288(%rsi), %ymm6
 vmovdqa 320(%rsi), %ymm7
 vmovdqa 352(%rsi), %ymm8
 vpmulhw %ymm0, %ymm5, %ymm5
 vpmulhw %ymm0, %ymm6, %ymm6
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm5, %ymm5
 vpmulhrsw %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm5, %ymm5
 vpand %ymm2, %ymm6, %ymm6
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm6, %ymm5, %ymm5
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm5, %ymm5
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpackuswb %ymm7, %ymm5, %ymm5
 vpermd %ymm5, %ymm4, %ymm5
 vmovdqu %ymm5, 64(%rdi)
 vmovdqa 384(%rsi), %ymm5
 vmovdqa 416(%rsi), %ymm6
 vmovdqa 448(%rsi), %ymm7
 vmovdqa 480(%rsi), %ymm8
 vpmulhw %ymm0, %ymm5, %ymm5
 vpmulhw %ymm0, %ymm6, %ymm6
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm5, %ymm5
 vpmulhrsw %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm5, %ymm5
 vpand %ymm2, %ymm6, %ymm6
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm6, %ymm5, %ymm5
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm5, %ymm5
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpackuswb %ymm7, %ymm5, %ymm5
 vpermd %ymm5, %ymm4, %ymm5
 vmovdqu %ymm5, 96(%rdi)

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOAD(%rdi,48)
        CFI_STACKLOAD(%rsi,56)
        CFI_INC_RSP(64)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d4_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
