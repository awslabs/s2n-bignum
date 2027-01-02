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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(md5_blocks_avx512vl)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(md5_blocks_avx512vl)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(md5_blocks_avx512vl)
        .text
        .balign 4

// The state is in the low 32-bit lanes of %xmm0-xmm3, with lanes 1-3 zero,
// so each auxiliary function is one vpternlogd. For step i the message word
// plus T[i] is formed in %eax and moved to %xmm4 with vmovd, off the critical
// path. I(0,0,0) is all ones and would make lanes 1-3 nonzero, so round 4
// computes ~I and subtracts it, with T[i] - 1 in place of T[i]. %xmm6-xmm9
// hold the state at the start of the block for the final additions.

S2N_BN_SYMBOL(md5_blocks_avx512vl):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_DEC_RSP(80)
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVE(%rdi,64)
        CFI_STACKSAVE(%rsi,72)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

        testq   %rdx, %rdx
        jz      Lmd5_blocks_avx512vl_end

        vmovd   (%rdi), %xmm0
        vmovd   4(%rdi), %xmm1
        vmovd   8(%rdi), %xmm2
        vmovd   12(%rdi), %xmm3

Lmd5_blocks_avx512vl_loop:
        vmovdqa %xmm0, %xmm6
        vmovdqa %xmm1, %xmm7
        vmovdqa %xmm2, %xmm8
        vmovdqa %xmm3, %xmm9
// Round 1
        movl    0(%rsi), %eax
        addl    $0xd76aa478, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xca, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $7, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    4(%rsi), %eax
        addl    $0xe8c7b756, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xca, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $12, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    8(%rsi), %eax
        addl    $0x242070db, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xca, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $17, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    12(%rsi), %eax
        addl    $0xc1bdceee, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xca, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $22, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    16(%rsi), %eax
        addl    $0xf57c0faf, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xca, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $7, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    20(%rsi), %eax
        addl    $0x4787c62a, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xca, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $12, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    24(%rsi), %eax
        addl    $0xa8304613, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xca, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $17, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    28(%rsi), %eax
        addl    $0xfd469501, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xca, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $22, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    32(%rsi), %eax
        addl    $0x698098d8, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xca, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $7, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    36(%rsi), %eax
        addl    $0x8b44f7af, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xca, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $12, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    40(%rsi), %eax
        addl    $0xffff5bb1, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xca, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $17, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    44(%rsi), %eax
        addl    $0x895cd7be, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xca, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $22, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    48(%rsi), %eax
        addl    $0x6b901122, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xca, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $7, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    52(%rsi), %eax
        addl    $0xfd987193, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xca, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $12, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    56(%rsi), %eax
        addl    $0xa679438e, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xca, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $17, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    60(%rsi), %eax
        addl    $0x49b40821, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xca, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $22, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
// Round 2
        movl    4(%rsi), %eax
        addl    $0xf61e2562, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xe4, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $5, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    24(%rsi), %eax
        addl    $0xc040b340, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xe4, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $9, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    44(%rsi), %eax
        addl    $0x265e5a51, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xe4, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $14, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    0(%rsi), %eax
        addl    $0xe9b6c7aa, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xe4, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $20, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    20(%rsi), %eax
        addl    $0xd62f105d, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xe4, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $5, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    40(%rsi), %eax
        addl    $0x02441453, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xe4, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $9, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    60(%rsi), %eax
        addl    $0xd8a1e681, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xe4, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $14, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    16(%rsi), %eax
        addl    $0xe7d3fbc8, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xe4, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $20, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    36(%rsi), %eax
        addl    $0x21e1cde6, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xe4, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $5, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    56(%rsi), %eax
        addl    $0xc33707d6, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xe4, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $9, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    12(%rsi), %eax
        addl    $0xf4d50d87, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xe4, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $14, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    32(%rsi), %eax
        addl    $0x455a14ed, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xe4, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $20, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    52(%rsi), %eax
        addl    $0xa9e3e905, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xe4, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $5, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    8(%rsi), %eax
        addl    $0xfcefa3f8, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xe4, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $9, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    28(%rsi), %eax
        addl    $0x676f02d9, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xe4, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $14, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    48(%rsi), %eax
        addl    $0x8d2a4c8a, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xe4, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $20, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
// Round 3
        movl    20(%rsi), %eax
        addl    $0xfffa3942, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0x96, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $4, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    32(%rsi), %eax
        addl    $0x8771f681, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0x96, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $11, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    44(%rsi), %eax
        addl    $0x6d9d6122, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0x96, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $16, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    56(%rsi), %eax
        addl    $0xfde5380c, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0x96, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $23, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    4(%rsi), %eax
        addl    $0xa4beea44, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0x96, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $4, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    16(%rsi), %eax
        addl    $0x4bdecfa9, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0x96, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $11, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    28(%rsi), %eax
        addl    $0xf6bb4b60, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0x96, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $16, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    40(%rsi), %eax
        addl    $0xbebfbc70, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0x96, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $23, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    52(%rsi), %eax
        addl    $0x289b7ec6, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0x96, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $4, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    0(%rsi), %eax
        addl    $0xeaa127fa, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0x96, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $11, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    12(%rsi), %eax
        addl    $0xd4ef3085, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0x96, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $16, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    24(%rsi), %eax
        addl    $0x04881d05, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0x96, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $23, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    36(%rsi), %eax
        addl    $0xd9d4d039, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0x96, %xmm3, %xmm2, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $4, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    48(%rsi), %eax
        addl    $0xe6db99e5, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0x96, %xmm2, %xmm1, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $11, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    60(%rsi), %eax
        addl    $0x1fa27cf8, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0x96, %xmm1, %xmm0, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $16, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    8(%rsi), %eax
        addl    $0xc4ac5665, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0x96, %xmm0, %xmm3, %xmm5
        vpaddd  %xmm5, %xmm4, %xmm4
        vprold  $23, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
// Round 4
        movl    0(%rsi), %eax
        addl    $0xf4292243, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xc6, %xmm3, %xmm2, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $6, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    28(%rsi), %eax
        addl    $0x432aff96, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xc6, %xmm2, %xmm1, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $10, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    56(%rsi), %eax
        addl    $0xab9423a6, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xc6, %xmm1, %xmm0, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $15, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    20(%rsi), %eax
        addl    $0xfc93a038, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xc6, %xmm0, %xmm3, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $21, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    48(%rsi), %eax
        addl    $0x655b59c2, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xc6, %xmm3, %xmm2, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $6, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    12(%rsi), %eax
        addl    $0x8f0ccc91, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xc6, %xmm2, %xmm1, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $10, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    40(%rsi), %eax
        addl    $0xffeff47c, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xc6, %xmm1, %xmm0, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $15, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    4(%rsi), %eax
        addl    $0x85845dd0, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xc6, %xmm0, %xmm3, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $21, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    32(%rsi), %eax
        addl    $0x6fa87e4e, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xc6, %xmm3, %xmm2, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $6, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    60(%rsi), %eax
        addl    $0xfe2ce6df, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xc6, %xmm2, %xmm1, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $10, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    24(%rsi), %eax
        addl    $0xa3014313, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xc6, %xmm1, %xmm0, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $15, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    52(%rsi), %eax
        addl    $0x4e0811a0, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xc6, %xmm0, %xmm3, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $21, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        movl    16(%rsi), %eax
        addl    $0xf7537e81, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm4
        vmovdqa %xmm1, %xmm5
        vpternlogd $0xc6, %xmm3, %xmm2, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $6, %xmm4, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm0
        movl    44(%rsi), %eax
        addl    $0xbd3af234, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm4
        vmovdqa %xmm0, %xmm5
        vpternlogd $0xc6, %xmm2, %xmm1, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $10, %xmm4, %xmm4
        vpaddd  %xmm0, %xmm4, %xmm3
        movl    8(%rsi), %eax
        addl    $0x2ad7d2ba, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm4
        vmovdqa %xmm3, %xmm5
        vpternlogd $0xc6, %xmm1, %xmm0, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $15, %xmm4, %xmm4
        vpaddd  %xmm3, %xmm4, %xmm2
        movl    36(%rsi), %eax
        addl    $0xeb86d390, %eax
        vmovd   %eax, %xmm4
        vpaddd  %xmm1, %xmm4, %xmm4
        vmovdqa %xmm2, %xmm5
        vpternlogd $0xc6, %xmm0, %xmm3, %xmm5
        vpsubd  %xmm5, %xmm4, %xmm4
        vprold  $21, %xmm4, %xmm4
        vpaddd  %xmm2, %xmm4, %xmm1
        vpaddd  %xmm6, %xmm0, %xmm0
        vpaddd  %xmm7, %xmm1, %xmm1
        vpaddd  %xmm8, %xmm2, %xmm2
        vpaddd  %xmm9, %xmm3, %xmm3

        addq    $64, %rsi
        decq    %rdx
        jnz     Lmd5_blocks_avx512vl_loop

        vmovd   %xmm0, (%rdi)
        vmovd   %xmm1, 4(%rdi)
        vmovd   %xmm2, 8(%rdi)
        vmovd   %xmm3, 12(%rdi)

Lmd5_blocks_avx512vl_end:
#if WINDOWS_ABI
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOAD(%rdi,64)
        CFI_STACKLOAD(%rsi,72)
        CFI_INC_RSP(80)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(md5_blocks_avx512vl)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
