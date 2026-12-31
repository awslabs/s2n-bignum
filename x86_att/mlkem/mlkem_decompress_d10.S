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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_decompress_d10_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_decompress_d10_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_decompress_d10_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_decompress_d10_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        mov %rcx, %rdi
        mov %rdx, %rsi
        mov %r8, %rdx
#endif

 mov $0xd013404, %eax
 vmovd %eax, %xmm0
 vpbroadcastd %xmm0, %ymm0
 mov $0x4, %eax
 vmovq %rax, %xmm1
 vpbroadcastq %xmm1, %ymm1
 mov $0x7fe01ff8, %eax
 vmovd %eax, %xmm2
 vpbroadcastd %xmm2, %ymm2
 vmovdqa (%rdx), %ymm3
 vmovdqu (%rsi), %xmm4
 vmovd 16(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, (%rdi)
 vmovdqu 20(%rsi), %xmm4
 vmovd 36(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 32(%rdi)
 vmovdqu 40(%rsi), %xmm4
 vmovd 56(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 64(%rdi)
 vmovdqu 60(%rsi), %xmm4
 vmovd 76(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 96(%rdi)
 vmovdqu 80(%rsi), %xmm4
 vmovd 96(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 128(%rdi)
 vmovdqu 100(%rsi), %xmm4
 vmovd 116(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 160(%rdi)
 vmovdqu 120(%rsi), %xmm4
 vmovd 136(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 192(%rdi)
 vmovdqu 140(%rsi), %xmm4
 vmovd 156(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 224(%rdi)
 vmovdqu 160(%rsi), %xmm4
 vmovd 176(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 256(%rdi)
 vmovdqu 180(%rsi), %xmm4
 vmovd 196(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 288(%rdi)
 vmovdqu 200(%rsi), %xmm4
 vmovd 216(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 320(%rdi)
 vmovdqu 220(%rsi), %xmm4
 vmovd 236(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 352(%rdi)
 vmovdqu 240(%rsi), %xmm4
 vmovd 256(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 384(%rdi)
 vmovdqu 260(%rsi), %xmm4
 vmovd 276(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 416(%rdi)
 vmovdqu 280(%rsi), %xmm4
 vmovd 296(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
 vpmulhrsw %ymm0, %ymm4, %ymm4
 vmovdqu %ymm4, 448(%rdi)
 vmovdqu 300(%rsi), %xmm4
 vmovd 316(%rsi), %xmm5
 vinserti128 $0x1, %xmm5, %ymm4, %ymm4
 vpermq $0x94, %ymm4, %ymm4
 vpshufb %ymm3, %ymm4, %ymm4
 vpsllvd %ymm1, %ymm4, %ymm4
 vpsrlw $0x1, %ymm4, %ymm4
 vpand %ymm2, %ymm4, %ymm4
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

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d10_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
