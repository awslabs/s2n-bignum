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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_decompress_d5_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_decompress_d5_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_decompress_d5_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_decompress_d5_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        mov %rcx, %rdi
        mov %rdx, %rsi
        mov %r8, %rdx
#endif

 mov $0xd010d01, %eax
 vmovd %eax, %xmm0
 vpbroadcastd %xmm0, %ymm0
 vmovdqa (%rdx), %ymm1
 vmovdqa 32(%rdx), %ymm2
 vmovdqa 64(%rdx), %ymm3
 vmovq (%rsi), %xmm4
 vpinsrw $0x4, 8(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, (%rdi)
 vmovq 10(%rsi), %xmm4
 vpinsrw $0x4, 18(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 32(%rdi)
 vmovq 20(%rsi), %xmm4
 vpinsrw $0x4, 28(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 64(%rdi)
 vmovq 30(%rsi), %xmm4
 vpinsrw $0x4, 38(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 96(%rdi)
 vmovq 40(%rsi), %xmm4
 vpinsrw $0x4, 48(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 128(%rdi)
 vmovq 50(%rsi), %xmm4
 vpinsrw $0x4, 58(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 160(%rdi)
 vmovq 60(%rsi), %xmm4
 vpinsrw $0x4, 68(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 192(%rdi)
 vmovq 70(%rsi), %xmm4
 vpinsrw $0x4, 78(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 224(%rdi)
 vmovq 80(%rsi), %xmm4
 vpinsrw $0x4, 88(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 256(%rdi)
 vmovq 90(%rsi), %xmm4
 vpinsrw $0x4, 98(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 288(%rdi)
 vmovq 100(%rsi), %xmm4
 vpinsrw $0x4, 108(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 320(%rdi)
 vmovq 110(%rsi), %xmm4
 vpinsrw $0x4, 118(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 352(%rdi)
 vmovq 120(%rsi), %xmm4
 vpinsrw $0x4, 128(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 384(%rdi)
 vmovq 130(%rsi), %xmm4
 vpinsrw $0x4, 138(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 416(%rdi)
 vmovq 140(%rsi), %xmm4
 vpinsrw $0x4, 148(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 448(%rdi)
 vmovq 150(%rsi), %xmm4
 vpinsrw $0x4, 158(%rsi), %xmm4, %xmm4
 vinserti128 $0x1, %xmm4, %ymm4, %ymm4
 vpshufb %ymm1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmullw %ymm3, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 480(%rdi)

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d5_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
