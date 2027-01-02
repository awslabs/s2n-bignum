// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// MD5 compression of n 64-byte blocks
// Inputs st[4], data[64*n], n; output st[4]
//
// Updates the MD5 state st (the words A, B, C, D of RFC 1321) by the
// compression function for each 64-byte block of data in turn. This is the
// block function only: padding and the length are the caller's. n may be
// zero. Requires AVX-512F and AVX-512VL.
//
// extern void md5_blocks_avx512vl(uint32_t st[static 4],
//                                 const uint8_t *data, uint64_t n);
//
// Standard x86-64 ABI: RDI = st, RSI = data, RDX = n
// Microsoft x64 ABI:   RCX = st, RDX = data, R8 = n
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"
        .intel_syntax noprefix

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(md5_blocks_avx512vl)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(md5_blocks_avx512vl)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(md5_blocks_avx512vl)
        .text
        .balign 4

// The state is in the low 32-bit lanes of xmm0-xmm3, with lanes 1-3 zero,
// so each auxiliary function is one vpternlogd. For step i the message word
// plus T[i] is formed in eax and moved to xmm4 with vmovd, off the critical
// path. I(0,0,0) is all ones and would make lanes 1-3 nonzero, so round 4
// computes ~I and subtracts it, with T[i] - 1 in place of T[i]. xmm6-xmm9
// hold the state at the start of the block for the final additions.

S2N_BN_SYMBOL(md5_blocks_avx512vl):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(80)
        CFI_STACKSAVEU(xmm6,0)
        CFI_STACKSAVEU(xmm7,16)
        CFI_STACKSAVEU(xmm8,32)
        CFI_STACKSAVEU(xmm9,48)
        CFI_STACKSAVE(rdi,64)
        CFI_STACKSAVE(rsi,72)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

        test    rdx, rdx
        jz      Lmd5_blocks_avx512vl_end

        vmovd   xmm0, [rdi]
        vmovd   xmm1, [rdi+4]
        vmovd   xmm2, [rdi+8]
        vmovd   xmm3, [rdi+12]

Lmd5_blocks_avx512vl_loop:
        vmovdqa xmm6, xmm0
        vmovdqa xmm7, xmm1
        vmovdqa xmm8, xmm2
        vmovdqa xmm9, xmm3
// Round 1
        mov     eax, [rsi+0]
        add     eax, 0xd76aa478
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 7
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+4]
        add     eax, 0xe8c7b756
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 12
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+8]
        add     eax, 0x242070db
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 17
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+12]
        add     eax, 0xc1bdceee
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 22
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+16]
        add     eax, 0xf57c0faf
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 7
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+20]
        add     eax, 0x4787c62a
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 12
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+24]
        add     eax, 0xa8304613
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 17
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+28]
        add     eax, 0xfd469501
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 22
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+32]
        add     eax, 0x698098d8
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 7
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+36]
        add     eax, 0x8b44f7af
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 12
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+40]
        add     eax, 0xffff5bb1
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 17
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+44]
        add     eax, 0x895cd7be
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 22
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+48]
        add     eax, 0x6b901122
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 7
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+52]
        add     eax, 0xfd987193
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 12
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+56]
        add     eax, 0xa679438e
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 17
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+60]
        add     eax, 0x49b40821
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xca
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 22
        vpaddd  xmm1, xmm4, xmm2
// Round 2
        mov     eax, [rsi+4]
        add     eax, 0xf61e2562
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 5
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+24]
        add     eax, 0xc040b340
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 9
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+44]
        add     eax, 0x265e5a51
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 14
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+0]
        add     eax, 0xe9b6c7aa
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 20
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+20]
        add     eax, 0xd62f105d
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 5
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+40]
        add     eax, 0x02441453
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 9
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+60]
        add     eax, 0xd8a1e681
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 14
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+16]
        add     eax, 0xe7d3fbc8
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 20
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+36]
        add     eax, 0x21e1cde6
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 5
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+56]
        add     eax, 0xc33707d6
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 9
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+12]
        add     eax, 0xf4d50d87
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 14
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+32]
        add     eax, 0x455a14ed
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 20
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+52]
        add     eax, 0xa9e3e905
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 5
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+8]
        add     eax, 0xfcefa3f8
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 9
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+28]
        add     eax, 0x676f02d9
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 14
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+48]
        add     eax, 0x8d2a4c8a
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xe4
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 20
        vpaddd  xmm1, xmm4, xmm2
// Round 3
        mov     eax, [rsi+20]
        add     eax, 0xfffa3942
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 4
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+32]
        add     eax, 0x8771f681
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 11
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+44]
        add     eax, 0x6d9d6122
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 16
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+56]
        add     eax, 0xfde5380c
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 23
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+4]
        add     eax, 0xa4beea44
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 4
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+16]
        add     eax, 0x4bdecfa9
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 11
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+28]
        add     eax, 0xf6bb4b60
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 16
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+40]
        add     eax, 0xbebfbc70
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 23
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+52]
        add     eax, 0x289b7ec6
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 4
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+0]
        add     eax, 0xeaa127fa
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 11
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+12]
        add     eax, 0xd4ef3085
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 16
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+24]
        add     eax, 0x04881d05
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 23
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+36]
        add     eax, 0xd9d4d039
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 4
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+48]
        add     eax, 0xe6db99e5
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 11
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+60]
        add     eax, 0x1fa27cf8
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 16
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+8]
        add     eax, 0xc4ac5665
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0x96
        vpaddd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 23
        vpaddd  xmm1, xmm4, xmm2
// Round 4
        mov     eax, [rsi+0]
        add     eax, 0xf4292243
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 6
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+28]
        add     eax, 0x432aff96
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 10
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+56]
        add     eax, 0xab9423a6
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 15
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+20]
        add     eax, 0xfc93a038
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 21
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+48]
        add     eax, 0x655b59c2
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 6
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+12]
        add     eax, 0x8f0ccc91
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 10
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+40]
        add     eax, 0xffeff47c
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 15
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+4]
        add     eax, 0x85845dd0
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 21
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+32]
        add     eax, 0x6fa87e4e
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 6
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+60]
        add     eax, 0xfe2ce6df
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 10
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+24]
        add     eax, 0xa3014313
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 15
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+52]
        add     eax, 0x4e0811a0
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 21
        vpaddd  xmm1, xmm4, xmm2
        mov     eax, [rsi+16]
        add     eax, 0xf7537e81
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm0
        vmovdqa xmm5, xmm1
        vpternlogd xmm5, xmm2, xmm3, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 6
        vpaddd  xmm0, xmm4, xmm1
        mov     eax, [rsi+44]
        add     eax, 0xbd3af234
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm3
        vmovdqa xmm5, xmm0
        vpternlogd xmm5, xmm1, xmm2, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 10
        vpaddd  xmm3, xmm4, xmm0
        mov     eax, [rsi+8]
        add     eax, 0x2ad7d2ba
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm2
        vmovdqa xmm5, xmm3
        vpternlogd xmm5, xmm0, xmm1, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 15
        vpaddd  xmm2, xmm4, xmm3
        mov     eax, [rsi+36]
        add     eax, 0xeb86d390
        vmovd   xmm4, eax
        vpaddd  xmm4, xmm4, xmm1
        vmovdqa xmm5, xmm2
        vpternlogd xmm5, xmm3, xmm0, 0xc6
        vpsubd  xmm4, xmm4, xmm5
        vprold  xmm4, xmm4, 21
        vpaddd  xmm1, xmm4, xmm2
        vpaddd  xmm0, xmm0, xmm6
        vpaddd  xmm1, xmm1, xmm7
        vpaddd  xmm2, xmm2, xmm8
        vpaddd  xmm3, xmm3, xmm9

        add     rsi, 64
        dec     rdx
        jnz     Lmd5_blocks_avx512vl_loop

        vmovd   [rdi], xmm0
        vmovd   [rdi+4], xmm1
        vmovd   [rdi+8], xmm2
        vmovd   [rdi+12], xmm3

Lmd5_blocks_avx512vl_end:
#if WINDOWS_ABI
        CFI_STACKLOADU(xmm6,0)
        CFI_STACKLOADU(xmm7,16)
        CFI_STACKLOADU(xmm8,32)
        CFI_STACKLOADU(xmm9,48)
        CFI_STACKLOAD(rdi,64)
        CFI_STACKLOAD(rsi,72)
        CFI_INC_RSP(80)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(md5_blocks_avx512vl)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
