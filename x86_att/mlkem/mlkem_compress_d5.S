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

#include "_internal_s2n_bignum_x86_att.h"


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
 mov $0x4000400, %eax
 vmovd %eax, %xmm1
 vpbroadcastd %xmm1, %ymm1
 mov $0x1f001f, %eax
 vmovd %eax, %xmm2
 vpbroadcastd %xmm2, %ymm2
 mov $0x20012001, %eax
 vmovd %eax, %xmm3
 vpbroadcastd %xmm3, %ymm3
 mov $0x4000001, %eax
 vmovd %eax, %xmm4
 vpbroadcastd %xmm4, %ymm4
 mov $0xc, %eax
 vmovq %rax, %xmm5
 vpbroadcastq %xmm5, %ymm5
 vmovdqa (%rdx), %ymm6
 vmovdqa (%rsi), %ymm7
 vmovdqa 32(%rsi), %ymm8
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpmaddwd %ymm4, %ymm7, %ymm7
 vpsllvd %ymm5, %ymm7, %ymm7
 vpsrlvq %ymm5, %ymm7, %ymm7
 vpshufb %ymm6, %ymm7, %ymm7
 vextracti128 $0x1, %ymm7, %xmm8
 vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
 vmovdqu %xmm7, (%rdi)
 vmovd %xmm8, 16(%rdi)
 vmovdqa 64(%rsi), %ymm7
 vmovdqa 96(%rsi), %ymm8
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpmaddwd %ymm4, %ymm7, %ymm7
 vpsllvd %ymm5, %ymm7, %ymm7
 vpsrlvq %ymm5, %ymm7, %ymm7
 vpshufb %ymm6, %ymm7, %ymm7
 vextracti128 $0x1, %ymm7, %xmm8
 vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
 vmovdqu %xmm7, 20(%rdi)
 vmovd %xmm8, 36(%rdi)
 vmovdqa 128(%rsi), %ymm7
 vmovdqa 160(%rsi), %ymm8
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpmaddwd %ymm4, %ymm7, %ymm7
 vpsllvd %ymm5, %ymm7, %ymm7
 vpsrlvq %ymm5, %ymm7, %ymm7
 vpshufb %ymm6, %ymm7, %ymm7
 vextracti128 $0x1, %ymm7, %xmm8
 vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
 vmovdqu %xmm7, 40(%rdi)
 vmovd %xmm8, 56(%rdi)
 vmovdqa 192(%rsi), %ymm7
 vmovdqa 224(%rsi), %ymm8
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpmaddwd %ymm4, %ymm7, %ymm7
 vpsllvd %ymm5, %ymm7, %ymm7
 vpsrlvq %ymm5, %ymm7, %ymm7
 vpshufb %ymm6, %ymm7, %ymm7
 vextracti128 $0x1, %ymm7, %xmm8
 vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
 vmovdqu %xmm7, 60(%rdi)
 vmovd %xmm8, 76(%rdi)
 vmovdqa 256(%rsi), %ymm7
 vmovdqa 288(%rsi), %ymm8
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpmaddwd %ymm4, %ymm7, %ymm7
 vpsllvd %ymm5, %ymm7, %ymm7
 vpsrlvq %ymm5, %ymm7, %ymm7
 vpshufb %ymm6, %ymm7, %ymm7
 vextracti128 $0x1, %ymm7, %xmm8
 vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
 vmovdqu %xmm7, 80(%rdi)
 vmovd %xmm8, 96(%rdi)
 vmovdqa 320(%rsi), %ymm7
 vmovdqa 352(%rsi), %ymm8
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpmaddwd %ymm4, %ymm7, %ymm7
 vpsllvd %ymm5, %ymm7, %ymm7
 vpsrlvq %ymm5, %ymm7, %ymm7
 vpshufb %ymm6, %ymm7, %ymm7
 vextracti128 $0x1, %ymm7, %xmm8
 vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
 vmovdqu %xmm7, 100(%rdi)
 vmovd %xmm8, 116(%rdi)
 vmovdqa 384(%rsi), %ymm7
 vmovdqa 416(%rsi), %ymm8
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpmaddwd %ymm4, %ymm7, %ymm7
 vpsllvd %ymm5, %ymm7, %ymm7
 vpsrlvq %ymm5, %ymm7, %ymm7
 vpshufb %ymm6, %ymm7, %ymm7
 vextracti128 $0x1, %ymm7, %xmm8
 vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
 vmovdqu %xmm7, 120(%rdi)
 vmovd %xmm8, 136(%rdi)
 vmovdqa 448(%rsi), %ymm7
 vmovdqa 480(%rsi), %ymm8
 vpmulhw %ymm0, %ymm7, %ymm7
 vpmulhw %ymm0, %ymm8, %ymm8
 vpmulhrsw %ymm1, %ymm7, %ymm7
 vpmulhrsw %ymm1, %ymm8, %ymm8
 vpand %ymm2, %ymm7, %ymm7
 vpand %ymm2, %ymm8, %ymm8
 vpackuswb %ymm8, %ymm7, %ymm7
 vpmaddubsw %ymm3, %ymm7, %ymm7
 vpmaddwd %ymm4, %ymm7, %ymm7
 vpsllvd %ymm5, %ymm7, %ymm7
 vpsrlvq %ymm5, %ymm7, %ymm7
 vpshufb %ymm6, %ymm7, %ymm7
 vextracti128 $0x1, %ymm7, %xmm8
 vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
 vmovdqu %xmm7, 140(%rdi)
 vmovd %xmm8, 156(%rdi)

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

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d5_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
