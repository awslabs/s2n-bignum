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

#include "_internal_s2n_bignum_x86.h"

.intel_syntax noprefix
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
        CFI_STACKSAVEU(xmm6,0)
        CFI_STACKSAVEU(xmm7,16)
        CFI_STACKSAVE(rdi,32)
        CFI_STACKSAVE(rsi,40)
        mov rdi, rcx
        mov rsi, rdx
        mov rdx, r8
#endif

 mov eax,0xd010d01
 vmovd xmm0,eax
 vpbroadcastd ymm0,xmm0
 mov eax,0x7ff07ff0
 vmovd xmm1,eax
 vpbroadcastd ymm1,xmm1
 vmovdqa ymm2,[rdx]
 vmovdqa ymm3,[32+rdx]
 vmovdqa ymm4,[64+rdx]
 vmovdqa ymm5,[96+rdx]
 vmovdqu xmm6,[rsi]
 vmovd xmm7,[16+rsi]
 vpinsrw xmm7,xmm7,[20+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [rdi],ymm6
 vmovdqu xmm6,[22+rsi]
 vmovd xmm7,[38+rsi]
 vpinsrw xmm7,xmm7,[42+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [32+rdi],ymm6
 vmovdqu xmm6,[44+rsi]
 vmovd xmm7,[60+rsi]
 vpinsrw xmm7,xmm7,[64+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [64+rdi],ymm6
 vmovdqu xmm6,[66+rsi]
 vmovd xmm7,[82+rsi]
 vpinsrw xmm7,xmm7,[86+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [96+rdi],ymm6
 vmovdqu xmm6,[88+rsi]
 vmovd xmm7,[104+rsi]
 vpinsrw xmm7,xmm7,[108+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [128+rdi],ymm6
 vmovdqu xmm6,[110+rsi]
 vmovd xmm7,[126+rsi]
 vpinsrw xmm7,xmm7,[130+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [160+rdi],ymm6
 vmovdqu xmm6,[132+rsi]
 vmovd xmm7,[148+rsi]
 vpinsrw xmm7,xmm7,[152+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [192+rdi],ymm6
 vmovdqu xmm6,[154+rsi]
 vmovd xmm7,[170+rsi]
 vpinsrw xmm7,xmm7,[174+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [224+rdi],ymm6
 vmovdqu xmm6,[176+rsi]
 vmovd xmm7,[192+rsi]
 vpinsrw xmm7,xmm7,[196+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [256+rdi],ymm6
 vmovdqu xmm6,[198+rsi]
 vmovd xmm7,[214+rsi]
 vpinsrw xmm7,xmm7,[218+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [288+rdi],ymm6
 vmovdqu xmm6,[220+rsi]
 vmovd xmm7,[236+rsi]
 vpinsrw xmm7,xmm7,[240+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [320+rdi],ymm6
 vmovdqu xmm6,[242+rsi]
 vmovd xmm7,[258+rsi]
 vpinsrw xmm7,xmm7,[262+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [352+rdi],ymm6
 vmovdqu xmm6,[264+rsi]
 vmovd xmm7,[280+rsi]
 vpinsrw xmm7,xmm7,[284+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [384+rdi],ymm6
 vmovdqu xmm6,[286+rsi]
 vmovd xmm7,[302+rsi]
 vpinsrw xmm7,xmm7,[306+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [416+rdi],ymm6
 vmovdqu xmm6,[308+rsi]
 vmovd xmm7,[324+rsi]
 vpinsrw xmm7,xmm7,[328+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [448+rdi],ymm6
 vmovdqu xmm6,[330+rsi]
 vmovd xmm7,[346+rsi]
 vpinsrw xmm7,xmm7,[350+rsi],0x2
 vinserti128 ymm6,ymm6,xmm7,0x1
 vpermq ymm6,ymm6,0x94
 vpshufb ymm6,ymm6,ymm2
 vpsrlvd ymm6,ymm6,ymm3
 vpsrlvq ymm6,ymm6,ymm4
 vpmullw ymm6,ymm6,ymm5
 vpsrlw ymm6,ymm6,0x1
 vpand ymm6,ymm6,ymm1
 vpmulhrsw ymm6,ymm6,ymm0
 vmovdqu [480+rdi],ymm6

// Clear upper YMM state so that legacy SSE code in the caller avoids
// SSE/AVX transition costs
 vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(xmm6,0)
        CFI_STACKLOADU(xmm7,16)
        CFI_STACKLOAD(rdi,32)
        CFI_STACKLOAD(rsi,40)
        CFI_INC_RSP(48)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d11_x86)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
