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

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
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
        CFI_STACKSAVEU(xmm6,0)
        CFI_STACKSAVEU(xmm7,16)
        CFI_STACKSAVEU(xmm8,32)
        CFI_STACKSAVEU(xmm9,48)
        CFI_STACKSAVEU(xmm10,64)
        CFI_STACKSAVEU(xmm11,80)
        CFI_STACKSAVEU(xmm12,96)
        CFI_STACKSAVEU(xmm13,112)
        CFI_STACKSAVEU(xmm14,128)
        CFI_STACKSAVEU(xmm15,144)
        CFI_STACKSAVE(rdi,160)
        CFI_STACKSAVE(rsi,168)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

        // Shuffle mask: expand 24 bytes (8 x 3-byte coefficients) into
        // 8 x 4-byte lanes (with a zero high byte in each).
        mov     r10, 0xff050403ff020100
        vmovq   xmm0, r10
        mov     r10, 0xff0b0a09ff080706
        vpinsrq xmm0, xmm0, r10, 0x1
        mov     r10, 0xff090807ff060504
        vmovq   xmm3, r10
        mov     r10, 0xff0f0e0dff0c0b0a
        vpinsrq xmm3, xmm3, r10, 0x1
        vinserti128 ymm0, ymm0, xmm3, 0x1

        // Mask 0x7fffff in all 8 lanes (keep low 23 bits)
        mov     r8d, 0x7fffff
        vmovd   xmm1, r8d
        vpbroadcastd ymm1, xmm1

        // Threshold q = 0x7fe001 in all 8 lanes
        mov     r8d, 0x7fe001
        vmovd   xmm2, r8d
        vpbroadcastd ymm2, xmm2

        // rax = accepted count, rcx = byte offset into buf
        xor     eax, eax
        xor     ecx, ecx

// Main loop: 48 input bytes (16 candidates) per iteration, for the first
// 768 bytes (256 candidates), so at most 256 coefficients are written.
Lmldsa_rej_uniform_VARIABLE_TIME_x86_loop:
        vpermq  ymm3, YMMWORD PTR [rsi+rcx], 0x94
        vpermq  ymm4, YMMWORD PTR [rsi+rcx+0x18], 0x94
        add     ecx, 0x30
        vpshufb ymm3, ymm3, ymm0
        vpshufb ymm4, ymm4, ymm0
        vpand   ymm3, ymm3, ymm1
        vpand   ymm4, ymm4, ymm1
        vpsubd  ymm5, ymm3, ymm2
        vpsubd  ymm6, ymm4, ymm2

        // Fast path: if all 16 candidates are valid, store them directly
        vpand   ymm7, ymm6, ymm5
        vmovmskps r8d, ymm7
        cmp     r8d, 0xff
        jne     Lmldsa_rej_uniform_VARIABLE_TIME_x86_compact
        vmovdqu YMMWORD PTR [rdi+4*rax], ymm3
        vmovdqu YMMWORD PTR [rdi+4*rax+0x20], ymm4
        add     eax, 0x10
        jmp     Lmldsa_rej_uniform_VARIABLE_TIME_x86_next

// Otherwise compact the valid candidates of each group of 8 to the front
Lmldsa_rej_uniform_VARIABLE_TIME_x86_compact:
        vmovmskps r8d, ymm5
        popcnt  r9d, r8d
        vmovq   xmm7, QWORD PTR [rdx+8*r8]
        vpmovzxbd ymm7, xmm7
        vpermd  ymm3, ymm7, ymm3
        vmovdqu YMMWORD PTR [rdi+4*rax], ymm3
        add     eax, r9d
        vmovmskps r8d, ymm6
        popcnt  r9d, r8d
        vmovq   xmm7, QWORD PTR [rdx+8*r8]
        vpmovzxbd ymm7, xmm7
        vpermd  ymm4, ymm7, ymm4
        vmovdqu YMMWORD PTR [rdi+4*rax], ymm4
        add     eax, r9d

Lmldsa_rej_uniform_VARIABLE_TIME_x86_next:
        cmp     ecx, 0x300
        jb      Lmldsa_rej_uniform_VARIABLE_TIME_x86_loop

// Scalar tail: one candidate at a time while fewer than 256 are accepted
// and a whole 3-byte candidate remains (offset <= 837)
Lmldsa_rej_uniform_VARIABLE_TIME_x86_scalar:
        cmp     eax, 0x100
        jae     Lmldsa_rej_uniform_VARIABLE_TIME_x86_done
        cmp     ecx, 0x345
        ja      Lmldsa_rej_uniform_VARIABLE_TIME_x86_done
        movzx   r8d, WORD PTR [rsi+rcx]
        movzx   r9d, BYTE PTR [rsi+rcx+2]
        shl     r9d, 0x10
        or      r8d, r9d
        and     r8d, 0x7fffff
        add     ecx, 0x3
        cmp     r8d, 0x7fe001
        jae     Lmldsa_rej_uniform_VARIABLE_TIME_x86_scalar
        mov     DWORD PTR [rdi+4*rax], r8d
        add     eax, 0x1
        jmp     Lmldsa_rej_uniform_VARIABLE_TIME_x86_scalar

Lmldsa_rej_uniform_VARIABLE_TIME_x86_done:
// Clear upper YMM state so that legacy SSE code in the caller, and the
// Windows ABI register restores below, avoid SSE/AVX transition costs
        vzeroupper

#if WINDOWS_ABI
        CFI_STACKLOADU(xmm6,0)
        CFI_STACKLOADU(xmm7,16)
        CFI_STACKLOADU(xmm8,32)
        CFI_STACKLOADU(xmm9,48)
        CFI_STACKLOADU(xmm10,64)
        CFI_STACKLOADU(xmm11,80)
        CFI_STACKLOADU(xmm12,96)
        CFI_STACKLOADU(xmm13,112)
        CFI_STACKLOADU(xmm14,128)
        CFI_STACKLOADU(xmm15,144)
        CFI_STACKLOAD(rdi,160)
        CFI_STACKLOAD(rsi,168)
        CFI_INC_RSP(176)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mldsa_rej_uniform_VARIABLE_TIME_x86)

#if defined(__linux__) && defined(__ELF__)
        .section .note.GNU-stack,"",%progbits
#endif
