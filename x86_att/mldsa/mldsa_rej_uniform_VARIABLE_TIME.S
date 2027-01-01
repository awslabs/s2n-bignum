// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Uniform rejection sampling for ML-DSA
// Input buf[840] (uint8_t); output r[256] (int32_t); table[2048] (uint64_t)
// Returns: number of valid coefficients in r (at most 256)
//
// This function implements the rejection-sampling loop for ML-DSA, extracting
// 23-bit coefficients from packed 24-bit input bytes and keeping only those
// strictly less than q = 8380417. A main AVX2 loop processes 48 bytes (16
// coefficients) per iteration over the first 768 bytes using VPERMQ+VPSHUFB
// extraction, VPAND masking and VPSUBD+VMOVMSKPS rejection. If all 16 are
// accepted they are stored directly; otherwise each group of 8 is compacted
// with VPERMD and the table. The main loop handles the first 256 candidates,
// so it cannot overflow the output. A scalar tail then handles the remaining
// bytes until 256 coefficients have been accepted.
//
// This implementation is derived from the public domain AVX2 Dilithium
// implementation from CRYSTALS-Dilithium optimized AVX2 implementation by
// Bai, Ducas, Kiltz, Lepoint, Lyubashevsky, Schwabe, Seiler, Stehlé
// (https://github.com/pq-crystals/dilithium/tree/master/avx2), via the
// mldsa-native project (mldsa/src/native/x86_64/src/mldsa_rej_uniform_avx2_asm.S
// at 1299d97c), whose fast path is from the zeroRISC lattice acceleration work.
//
// extern uint32_t mldsa_rej_uniform_VARIABLE_TIME_x86
//   (int32_t r[static 256],
//    const uint8_t buf[static 840],
//    const uint64_t table[static 256]);
//
// Standard x86-64 ABI: RDI = r, RSI = buf, RDX = table
// Microsoft x64 ABI:   RCX = r, RDX = buf, R8 = table
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mldsa_rej_uniform_VARIABLE_TIME_x86)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mldsa_rej_uniform_VARIABLE_TIME_x86)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mldsa_rej_uniform_VARIABLE_TIME_x86)
        .text
        .balign 32

S2N_BN_SYMBOL(mldsa_rej_uniform_VARIABLE_TIME_x86):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(176)
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVEU(%xmm10,64)
        CFI_STACKSAVEU(%xmm11,80)
        CFI_STACKSAVEU(%xmm12,96)
        CFI_STACKSAVEU(%xmm13,112)
        CFI_STACKSAVEU(%xmm14,128)
        CFI_STACKSAVEU(%xmm15,144)
        CFI_STACKSAVE(%rdi,160)
        CFI_STACKSAVE(%rsi,168)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

        // Shuffle mask: expand 24 bytes (8 x 3-byte coefficients) into
        // 8 x 4-byte lanes (with a zero high byte in each).
        movq    $0xff050403ff020100, %r10
        vmovq   %r10, %xmm0
        movq    $0xff0b0a09ff080706, %r10
        vpinsrq $0x1, %r10, %xmm0, %xmm0
        movq    $0xff090807ff060504, %r10
        vmovq   %r10, %xmm3
        movq    $0xff0f0e0dff0c0b0a, %r10
        vpinsrq $0x1, %r10, %xmm3, %xmm3
        vinserti128 $0x1, %xmm3, %ymm0, %ymm0

        // Mask 0x7fffff in all 8 lanes (keep low 23 bits)
        movl    $0x7fffff, %r8d
        vmovd   %r8d, %xmm1
        vpbroadcastd %xmm1, %ymm1

        // Threshold q = 0x7fe001 in all 8 lanes
        movl    $0x7fe001, %r8d
        vmovd   %r8d, %xmm2
        vpbroadcastd %xmm2, %ymm2

        // %rax = accepted count, %rcx = byte offset into buf
        xorl    %eax, %eax
        xorl    %ecx, %ecx

// Main loop: 48 input bytes (16 candidates) per iteration, for the first
// 768 bytes (256 candidates), so at most 256 coefficients are written.
Lmldsa_rej_uniform_VARIABLE_TIME_x86_loop:
        vpermq  $0x94,  (%rsi,%rcx), %ymm3
        vpermq  $0x94,  0x18(%rsi,%rcx,1), %ymm4
        addl    $0x30, %ecx
        vpshufb %ymm0, %ymm3, %ymm3
        vpshufb %ymm0, %ymm4, %ymm4
        vpand   %ymm1, %ymm3, %ymm3
        vpand   %ymm1, %ymm4, %ymm4
        vpsubd  %ymm2, %ymm3, %ymm5
        vpsubd  %ymm2, %ymm4, %ymm6

        // Fast path: if all 16 candidates are valid, store them directly
        vpand   %ymm5, %ymm6, %ymm7
        vmovmskps %ymm7, %r8d
        cmpl    $0xff, %r8d
        jne     Lmldsa_rej_uniform_VARIABLE_TIME_x86_compact
        vmovdqu %ymm3,  (%rdi,%rax,4)
        vmovdqu %ymm4,  0x20(%rdi,%rax,4)
        addl    $0x10, %eax
        jmp     Lmldsa_rej_uniform_VARIABLE_TIME_x86_next

// Otherwise compact the valid candidates of each group of 8 to the front
Lmldsa_rej_uniform_VARIABLE_TIME_x86_compact:
        vmovmskps %ymm5, %r8d
        popcnt  %r8d, %r9d
        vmovq    (%rdx,%r8,8), %xmm7
        vpmovzxbd %xmm7, %ymm7
        vpermd  %ymm3, %ymm7, %ymm3
        vmovdqu %ymm3,  (%rdi,%rax,4)
        addl    %r9d, %eax
        vmovmskps %ymm6, %r8d
        popcnt  %r8d, %r9d
        vmovq    (%rdx,%r8,8), %xmm7
        vpmovzxbd %xmm7, %ymm7
        vpermd  %ymm4, %ymm7, %ymm4
        vmovdqu %ymm4,  (%rdi,%rax,4)
        addl    %r9d, %eax

Lmldsa_rej_uniform_VARIABLE_TIME_x86_next:
        cmpl    $0x300, %ecx
        jb      Lmldsa_rej_uniform_VARIABLE_TIME_x86_loop

// Scalar tail: one candidate at a time while fewer than 256 are accepted
// and a whole 3-byte candidate remains (offset <= 837)
Lmldsa_rej_uniform_VARIABLE_TIME_x86_scalar:
        cmpl    $0x100, %eax
        jae     Lmldsa_rej_uniform_VARIABLE_TIME_x86_done
        cmpl    $0x345, %ecx
        ja      Lmldsa_rej_uniform_VARIABLE_TIME_x86_done
        movzwl (%rsi,%rcx), %r8d
        movzbl 2(%rsi,%rcx,1), %r9d
        shll    $0x10, %r9d
        orl     %r9d, %r8d
        andl    $0x7fffff, %r8d
        addl    $0x3, %ecx
        cmpl    $0x7fe001, %r8d
        jae     Lmldsa_rej_uniform_VARIABLE_TIME_x86_scalar
        movl    %r8d,  (%rdi,%rax,4)
        addl    $0x1, %eax
        jmp     Lmldsa_rej_uniform_VARIABLE_TIME_x86_scalar

Lmldsa_rej_uniform_VARIABLE_TIME_x86_done:
// Clear upper YMM state so that legacy SSE code in the caller, and the
// Windows ABI register restores below, avoid SSE/AVX transition costs
        vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOADU(%xmm10,64)
        CFI_STACKLOADU(%xmm11,80)
        CFI_STACKLOADU(%xmm12,96)
        CFI_STACKLOADU(%xmm13,112)
        CFI_STACKLOADU(%xmm14,128)
        CFI_STACKLOADU(%xmm15,144)
        CFI_STACKLOAD(%rdi,160)
        CFI_STACKLOAD(%rsi,168)
        CFI_INC_RSP(176)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mldsa_rej_uniform_VARIABLE_TIME_x86)

#if defined(__linux__) && defined(__ELF__)
        .section .note.GNU-stack,"",%progbits
#endif
