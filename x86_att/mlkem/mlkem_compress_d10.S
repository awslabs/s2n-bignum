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

#include "_internal_s2n_bignum_x86_att.h"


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
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVEU(%xmm10,64)
        CFI_STACKSAVE(%rdi,80)
        CFI_STACKSAVE(%rsi,88)
        mov %rcx, %rdi
        mov %rdx, %rsi
        mov %r8, %rdx
#endif

 mov $0x4ebf4ebf, %eax
 vmovd %eax, %xmm0
 vpbroadcastd %xmm0, %ymm0
 vpsllw $0x3, %ymm0, %ymm1
 mov $0xf000f, %eax
 vmovd %eax, %xmm2
 vpbroadcastd %xmm2, %ymm2
 mov $0x10001000, %eax
 vmovd %eax, %xmm3
 vpbroadcastd %xmm3, %ymm3
 mov $0x3ff03ff, %eax
 vmovd %eax, %xmm4
 vpbroadcastd %xmm4, %ymm4
 movabs $0x400000104000001, %rax
 vmovq %rax, %xmm5
 vpbroadcastq %xmm5, %ymm5
 mov $0xc, %eax
 vmovq %rax, %xmm6
 vpbroadcastq %xmm6, %ymm6
 vmovdqa (%rdx), %ymm7
 vmovdqa (%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, (%rdi)
 vmovd %xmm9, 16(%rdi)
 vmovdqa 32(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 20(%rdi)
 vmovd %xmm9, 36(%rdi)
 vmovdqa 64(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 40(%rdi)
 vmovd %xmm9, 56(%rdi)
 vmovdqa 96(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 60(%rdi)
 vmovd %xmm9, 76(%rdi)
 vmovdqa 128(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 80(%rdi)
 vmovd %xmm9, 96(%rdi)
 vmovdqa 160(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 100(%rdi)
 vmovd %xmm9, 116(%rdi)
 vmovdqa 192(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 120(%rdi)
 vmovd %xmm9, 136(%rdi)
 vmovdqa 224(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 140(%rdi)
 vmovd %xmm9, 156(%rdi)
 vmovdqa 256(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 160(%rdi)
 vmovd %xmm9, 176(%rdi)
 vmovdqa 288(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 180(%rdi)
 vmovd %xmm9, 196(%rdi)
 vmovdqa 320(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 200(%rdi)
 vmovd %xmm9, 216(%rdi)
 vmovdqa 352(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 220(%rdi)
 vmovd %xmm9, 236(%rdi)
 vmovdqa 384(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 240(%rdi)
 vmovd %xmm9, 256(%rdi)
 vmovdqa 416(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 260(%rdi)
 vmovd %xmm9, 276(%rdi)
 vmovdqa 448(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 280(%rdi)
 vmovd %xmm9, 296(%rdi)
 vmovdqa 480(%rsi), %ymm8
 vpmullw %ymm1, %ymm8, %ymm9
 vpaddw %ymm2, %ymm8, %ymm10
 vpsllw $0x3, %ymm8, %ymm8
 vpmulhw %ymm0, %ymm8, %ymm8
 vpsubw %ymm10, %ymm9, %ymm10
 vpandn %ymm10, %ymm9, %ymm9
 vpsrlw $0xf, %ymm9, %ymm9
 vpsubw %ymm9, %ymm8, %ymm8
 vpmulhrsw %ymm3, %ymm8, %ymm8
 vpand %ymm4, %ymm8, %ymm8
 vpmaddwd %ymm5, %ymm8, %ymm8
 vpsllvd %ymm6, %ymm8, %ymm8
 vpsrlq $0xc, %ymm8, %ymm8
 vpshufb %ymm7, %ymm8, %ymm8
 vextracti128 $0x1, %ymm8, %xmm9
 vpblendw $0xe0, %xmm9, %xmm8, %xmm8
 vmovdqu %xmm8, 300(%rdi)
 vmovd %xmm9, 316(%rdi)

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOADU(%xmm10,64)
        CFI_STACKLOAD(%rdi,80)
        CFI_STACKLOAD(%rsi,88)
        CFI_INC_RSP(96)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d10_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
