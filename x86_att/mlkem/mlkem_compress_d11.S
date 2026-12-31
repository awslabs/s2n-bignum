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

#include "_internal_s2n_bignum_x86_att.h"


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
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVEU(%xmm10,64)
        CFI_STACKSAVEU(%xmm11,80)
        CFI_STACKSAVE(%rdi,96)
        CFI_STACKSAVE(%rsi,104)
        mov %rcx, %rdi
        mov %rdx, %rsi
        mov %r8, %rdx
#endif

 mov $0x4ebf4ebf, %eax
 vmovd %eax, %xmm0
 vpbroadcastd %xmm0, %ymm0
 vpsllw $0x3, %ymm0, %ymm1
 mov $0x240024, %eax
 vmovd %eax, %xmm2
 vpbroadcastd %xmm2, %ymm2
 mov $0x20002000, %eax
 vmovd %eax, %xmm3
 vpbroadcastd %xmm3, %ymm3
 mov $0x7ff07ff, %eax
 vmovd %eax, %xmm4
 vpbroadcastd %xmm4, %ymm4
 movabs $0x800000108000001, %rax
 vmovq %rax, %xmm5
 vpbroadcastq %xmm5, %ymm5
 mov $0xa, %eax
 vmovq %rax, %xmm6
 vpbroadcastq %xmm6, %ymm6
 vmovdqa (%rdx), %ymm7
 vmovdqa 32(%rdx), %ymm8
 vmovdqa (%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, (%rdi)
 vmovd %xmm10, 16(%rdi)
 vpextrw $0x2, %xmm10, 20(%rdi)
 vmovdqa 32(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 22(%rdi)
 vmovd %xmm10, 38(%rdi)
 vpextrw $0x2, %xmm10, 42(%rdi)
 vmovdqa 64(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 44(%rdi)
 vmovd %xmm10, 60(%rdi)
 vpextrw $0x2, %xmm10, 64(%rdi)
 vmovdqa 96(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 66(%rdi)
 vmovd %xmm10, 82(%rdi)
 vpextrw $0x2, %xmm10, 86(%rdi)
 vmovdqa 128(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 88(%rdi)
 vmovd %xmm10, 104(%rdi)
 vpextrw $0x2, %xmm10, 108(%rdi)
 vmovdqa 160(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 110(%rdi)
 vmovd %xmm10, 126(%rdi)
 vpextrw $0x2, %xmm10, 130(%rdi)
 vmovdqa 192(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 132(%rdi)
 vmovd %xmm10, 148(%rdi)
 vpextrw $0x2, %xmm10, 152(%rdi)
 vmovdqa 224(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 154(%rdi)
 vmovd %xmm10, 170(%rdi)
 vpextrw $0x2, %xmm10, 174(%rdi)
 vmovdqa 256(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 176(%rdi)
 vmovd %xmm10, 192(%rdi)
 vpextrw $0x2, %xmm10, 196(%rdi)
 vmovdqa 288(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 198(%rdi)
 vmovd %xmm10, 214(%rdi)
 vpextrw $0x2, %xmm10, 218(%rdi)
 vmovdqa 320(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 220(%rdi)
 vmovd %xmm10, 236(%rdi)
 vpextrw $0x2, %xmm10, 240(%rdi)
 vmovdqa 352(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 242(%rdi)
 vmovd %xmm10, 258(%rdi)
 vpextrw $0x2, %xmm10, 262(%rdi)
 vmovdqa 384(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 264(%rdi)
 vmovd %xmm10, 280(%rdi)
 vpextrw $0x2, %xmm10, 284(%rdi)
 vmovdqa 416(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 286(%rdi)
 vmovd %xmm10, 302(%rdi)
 vpextrw $0x2, %xmm10, 306(%rdi)
 vmovdqa 448(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 308(%rdi)
 vmovd %xmm10, 324(%rdi)
 vpextrw $0x2, %xmm10, 328(%rdi)
 vmovdqa 480(%rsi), %ymm9
 vpmullw %ymm1, %ymm9, %ymm10
 vpaddw %ymm2, %ymm9, %ymm11
 vpsllw $0x3, %ymm9, %ymm9
 vpmulhw %ymm0, %ymm9, %ymm9
 vpsubw %ymm11, %ymm10, %ymm11
 vpandn %ymm11, %ymm10, %ymm10
 vpsrlw $0xf, %ymm10, %ymm10
 vpsubw %ymm10, %ymm9, %ymm9
 vpmulhrsw %ymm3, %ymm9, %ymm9
 vpand %ymm4, %ymm9, %ymm9
 vpmaddwd %ymm5, %ymm9, %ymm9
 vpsllvd %ymm6, %ymm9, %ymm9
 vpsrldq $0x8, %ymm9, %ymm10
 vpsrlvq %ymm7, %ymm9, %ymm9
 vpsllq $0x22, %ymm10, %ymm10
 vpaddq %ymm10, %ymm9, %ymm9
 vpshufb %ymm8, %ymm9, %ymm9
 vextracti128 $0x1, %ymm9, %xmm10
 vpblendvb %xmm8, %xmm10, %xmm9, %xmm9
 vmovdqu %xmm9, 330(%rdi)
 vmovd %xmm10, 346(%rdi)
 vpextrw $0x2, %xmm10, 350(%rdi)

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOADU(%xmm10,64)
        CFI_STACKLOADU(%xmm11,80)
        CFI_STACKLOAD(%rdi,96)
        CFI_STACKLOAD(%rsi,104)
        CFI_INC_RSP(112)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d11_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
