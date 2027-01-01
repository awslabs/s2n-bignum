// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Decompress ML-KEM polynomial coefficients from 11 bits each
// Inputs a[352] (bytes), data[128] (bytes); output r[256] (signed 16-bit words)
//
// The 11-bit fields x packed little-endian in a[352] are each mapped to
// round(3329 * x / 2^11) (Decompress_11 in FIPS 203), giving
// coefficients r[i] with 0 <= r[i] < 3329.
//
// The data argument must point to a 32-byte aligned copy of the 128-byte
// constant table mlk_decompress_d11_data from mlkem-native
// (mlkem/src/native/x86_64/src/compress_consts.c), also given as
// "mlkem_decompress_d11_data_x86" in tests/test.c.
//
// extern void mlkem_decompress_d11_x86(int16_t r[static 256],const uint8_t a[static 352],const uint8_t data[static 128]);
//
// Standard x86-64 ABI: RDI = r, RSI = a, RDX = data
// Microsoft x64 ABI:   RCX = r, RDX = a, R8 = data
//
// Derived from mlkem_poly_decompress_d11_avx2_asm.S in mlkem-native
// (commit 5bf5679d, mlkem/src/native/x86_64/src).
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_decompress_d11_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_decompress_d11_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_decompress_d11_x86)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_decompress_d11_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(48)
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVE(%rdi,32)
        CFI_STACKSAVE(%rsi,40)
        mov %rcx, %rdi
        mov %rdx, %rsi
        mov %r8, %rdx
#endif

 mov $0xd010d01, %eax
 vmovd %eax, %xmm0
 vpbroadcastd %xmm0, %ymm0
 mov $0x7ff07ff0, %eax
 vmovd %eax, %xmm1
 vpbroadcastd %xmm1, %ymm1
 vmovdqa (%rdx), %ymm2
 vmovdqa 32(%rdx), %ymm3
 vmovdqa 64(%rdx), %ymm4
 vmovdqa 96(%rdx), %ymm5
 vmovdqu (%rsi), %xmm6
 vmovd 16(%rsi), %xmm7
 vpinsrw $0x2, 20(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, (%rdi)
 vmovdqu 22(%rsi), %xmm6
 vmovd 38(%rsi), %xmm7
 vpinsrw $0x2, 42(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 32(%rdi)
 vmovdqu 44(%rsi), %xmm6
 vmovd 60(%rsi), %xmm7
 vpinsrw $0x2, 64(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 64(%rdi)
 vmovdqu 66(%rsi), %xmm6
 vmovd 82(%rsi), %xmm7
 vpinsrw $0x2, 86(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 96(%rdi)
 vmovdqu 88(%rsi), %xmm6
 vmovd 104(%rsi), %xmm7
 vpinsrw $0x2, 108(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 128(%rdi)
 vmovdqu 110(%rsi), %xmm6
 vmovd 126(%rsi), %xmm7
 vpinsrw $0x2, 130(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 160(%rdi)
 vmovdqu 132(%rsi), %xmm6
 vmovd 148(%rsi), %xmm7
 vpinsrw $0x2, 152(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 192(%rdi)
 vmovdqu 154(%rsi), %xmm6
 vmovd 170(%rsi), %xmm7
 vpinsrw $0x2, 174(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 224(%rdi)
 vmovdqu 176(%rsi), %xmm6
 vmovd 192(%rsi), %xmm7
 vpinsrw $0x2, 196(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 256(%rdi)
 vmovdqu 198(%rsi), %xmm6
 vmovd 214(%rsi), %xmm7
 vpinsrw $0x2, 218(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 288(%rdi)
 vmovdqu 220(%rsi), %xmm6
 vmovd 236(%rsi), %xmm7
 vpinsrw $0x2, 240(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 320(%rdi)
 vmovdqu 242(%rsi), %xmm6
 vmovd 258(%rsi), %xmm7
 vpinsrw $0x2, 262(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 352(%rdi)
 vmovdqu 264(%rsi), %xmm6
 vmovd 280(%rsi), %xmm7
 vpinsrw $0x2, 284(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 384(%rdi)
 vmovdqu 286(%rsi), %xmm6
 vmovd 302(%rsi), %xmm7
 vpinsrw $0x2, 306(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 416(%rdi)
 vmovdqu 308(%rsi), %xmm6
 vmovd 324(%rsi), %xmm7
 vpinsrw $0x2, 328(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 448(%rdi)
 vmovdqu 330(%rsi), %xmm6
 vmovd 346(%rsi), %xmm7
 vpinsrw $0x2, 350(%rsi), %xmm7, %xmm7
 vinserti128 $0x1, %xmm7, %ymm6, %ymm6
 vpermq $0x94, %ymm6, %ymm6
 vpshufb %ymm2, %ymm6, %ymm6
 vpsrlvd %ymm3, %ymm6, %ymm6
 vpsrlvq %ymm4, %ymm6, %ymm6
 vpmullw %ymm5, %ymm6, %ymm6
 vpsrlw $0x1, %ymm6, %ymm6
 vpand %ymm1, %ymm6, %ymm6
 vpmulhrsw %ymm0, %ymm6, %ymm6
 vmovdqu %ymm6, 480(%rdi)

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOAD(%rdi,32)
        CFI_STACKLOAD(%rsi,40)
        CFI_INC_RSP(48)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d11_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
