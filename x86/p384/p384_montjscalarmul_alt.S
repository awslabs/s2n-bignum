// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery-Jacobian form scalar multiplication for P-384
// Input scalar[6], point[18]; output res[18]
//
// extern void p384_montjscalarmul_alt
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18]);
//
// This function is a variant of its affine point version p384_scalarmul.
// Here, input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain. Thus, if priming indicates
// Montgomery form, x' = (2^384 * x) mod p_384 etc., each point argument
// is a triple (x',y',z') representing the affine point (x/z^2,y/z^3) when
// z' is nonzero or the point at infinity (group identity) if z' = 0.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-384, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_384) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"


        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjscalarmul_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjscalarmul_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjscalarmul_alt)
        .text
        .balign 32

// Size of individual field elements

#define NUMSIZE 48
#define JACSIZE (3*NUMSIZE)

// Intermediate variables on the stack.
// The table is 16 entries, each of size JACSIZE = 3 * NUMSIZE
// Uppercase syntactic variants make x86_att version simpler to generate.

#define SCALARB (0*NUMSIZE)
#define scalarb rsp+(0*NUMSIZE)
#define ACC (1*NUMSIZE)
#define acc rsp+(1*NUMSIZE)
#define TABENT (4*NUMSIZE)
#define tabent rsp+(4*NUMSIZE)

#define TAB (7*NUMSIZE)
#define tab rsp+(7*NUMSIZE)

// Temporaries for the conversion of the table to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of
// the current z coordinate together with its square and cube.

#define PRODZ (55*NUMSIZE)
#define INVP (70*NUMSIZE)
#define INVZ (71*NUMSIZE)
#define INVZ2 (72*NUMSIZE)
#define INVZ3 (73*NUMSIZE)

#define res [rsp+(74*NUMSIZE)]

#define NSPACE 75*NUMSIZE

// Avoid using .rep for the sake of the BoringSSL/AWS-LC delocator,
// which doesn't accept repetitions, assembler macros etc.

#define selectblock_xz(I)                         \
        cmp     rdi, I;                           \
        cmovz   rax, [rsp+TAB+JACSIZE*(I-1)];     \
        cmovz   rbx, [rsp+TAB+JACSIZE*(I-1)+8];   \
        cmovz   rcx, [rsp+TAB+JACSIZE*(I-1)+16];  \
        cmovz   rdx, [rsp+TAB+JACSIZE*(I-1)+24];  \
        cmovz   r8, [rsp+TAB+JACSIZE*(I-1)+32];   \
        cmovz   r9, [rsp+TAB+JACSIZE*(I-1)+40];   \
        cmovz   r10, [rsp+TAB+JACSIZE*(I-1)+96];  \
        cmovz   r11, [rsp+TAB+JACSIZE*(I-1)+104]; \
        cmovz   r12, [rsp+TAB+JACSIZE*(I-1)+112]; \
        cmovz   r13, [rsp+TAB+JACSIZE*(I-1)+120]; \
        cmovz   r14, [rsp+TAB+JACSIZE*(I-1)+128]; \
        cmovz   r15, [rsp+TAB+JACSIZE*(I-1)+136]

#define selectblock_y(I)                          \
        cmp     rdi, I;                           \
        cmovz   rax, [rsp+TAB+JACSIZE*(I-1)+48];  \
        cmovz   rbx, [rsp+TAB+JACSIZE*(I-1)+56];  \
        cmovz   rcx, [rsp+TAB+JACSIZE*(I-1)+64];  \
        cmovz   rdx, [rsp+TAB+JACSIZE*(I-1)+72];  \
        cmovz   r8, [rsp+TAB+JACSIZE*(I-1)+80];   \
        cmovz   r9, [rsp+TAB+JACSIZE*(I-1)+88]

// The same for the main loop's affine table entries (x and y only)

#define selectblock_xy(I)                         \
        cmp     rdi, I;                           \
        cmovz   rax, [rsp+TAB+JACSIZE*(I-1)];     \
        cmovz   rbx, [rsp+TAB+JACSIZE*(I-1)+8];   \
        cmovz   rcx, [rsp+TAB+JACSIZE*(I-1)+16];  \
        cmovz   rdx, [rsp+TAB+JACSIZE*(I-1)+24];  \
        cmovz   r8, [rsp+TAB+JACSIZE*(I-1)+32];   \
        cmovz   r9, [rsp+TAB+JACSIZE*(I-1)+40];   \
        cmovz   r10, [rsp+TAB+JACSIZE*(I-1)+48];  \
        cmovz   r11, [rsp+TAB+JACSIZE*(I-1)+56];  \
        cmovz   r12, [rsp+TAB+JACSIZE*(I-1)+64];  \
        cmovz   r13, [rsp+TAB+JACSIZE*(I-1)+72];  \
        cmovz   r14, [rsp+TAB+JACSIZE*(I-1)+80];  \
        cmovz   r15, [rsp+TAB+JACSIZE*(I-1)+88]

S2N_BN_SYMBOL(p384_montjscalarmul_alt):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
        CFI_CALL(Lp384_montjscalarmul_alt_standard)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmul_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_standard)
Lp384_montjscalarmul_alt_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(r15)
        CFI_PUSH(r14)
        CFI_PUSH(r13)
        CFI_PUSH(r12)
        CFI_PUSH(rbp)
        CFI_PUSH(rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the "res" input argument; others get processed early.

        mov     res, rdi

// Reduce the input scalar mod n_384, i.e. conditionally subtract n_384.
// Store it to "scalarb".

        mov     r8, [rsi]
        mov     rax, 0xecec196accc52973
        sub     r8, rax
        mov     r9, [rsi+8]
        mov     rax, 0x581a0db248b0a77a
        sbb     r9, rax
        mov     r10, [rsi+16]
        mov     rax, 0xc7634d81f4372ddf
        sbb     r10, rax
        mov     r11, [rsi+24]
        mov     rax, 0xffffffffffffffff
        sbb     r11, rax
        mov     r12, [rsi+32]
        sbb     r12, rax
        mov     r13, [rsi+40]
        sbb     r13, rax

        cmovc   r8, [rsi]
        cmovc   r9, [rsi+8]
        cmovc   r10, [rsi+16]
        cmovc   r11, [rsi+24]
        cmovc   r12, [rsi+32]
        cmovc   r13, [rsi+40]

        mov     [rsp+SCALARB], r8
        mov     [rsp+SCALARB+8], r9
        mov     [rsp+SCALARB+16], r10
        mov     [rsp+SCALARB+24], r11
        mov     [rsp+SCALARB+32], r12
        mov     [rsp+SCALARB+40], r13

// Set the tab[0] table entry to the input point = 1 * P

        mov     rax, [rdx]
        mov     [rsp+TAB], rax
        mov     rax, [rdx+8]
        mov     [rsp+TAB+8], rax

        mov     rax, [rdx+16]
        mov     [rsp+TAB+16], rax
        mov     rax, [rdx+24]
        mov     [rsp+TAB+24], rax

        mov     rax, [rdx+32]
        mov     [rsp+TAB+32], rax
        mov     rax, [rdx+40]
        mov     [rsp+TAB+40], rax

        mov     rax, [rdx+48]
        mov     [rsp+TAB+48], rax
        mov     rax, [rdx+56]
        mov     [rsp+TAB+56], rax

        mov     rax, [rdx+64]
        mov     [rsp+TAB+64], rax
        mov     rax, [rdx+72]
        mov     [rsp+TAB+72], rax

        mov     rax, [rdx+80]
        mov     [rsp+TAB+80], rax
        mov     rax, [rdx+88]
        mov     [rsp+TAB+88], rax

        mov     rax, [rdx+96]
        mov     [rsp+TAB+96], rax
        mov     rax, [rdx+104]
        mov     [rsp+TAB+104], rax

        mov     rax, [rdx+112]
        mov     [rsp+TAB+112], rax
        mov     rax, [rdx+120]
        mov     [rsp+TAB+120], rax

        mov     rax, [rdx+128]
        mov     [rsp+TAB+128], rax
        mov     rax, [rdx+136]
        mov     [rsp+TAB+136], rax

// Compute and record tab[1] = 2 * p, ..., tab[15] = 16 * P

        lea     rdi, [rsp+TAB+JACSIZE*1]
        lea     rsi, [rsp+TAB]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rdi, [rsp+TAB+JACSIZE*2]
        lea     rsi, [rsp+TAB+JACSIZE*1]
        lea     rdx, [rsp+TAB]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        lea     rdi, [rsp+TAB+JACSIZE*3]
        lea     rsi, [rsp+TAB+JACSIZE*1]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rdi, [rsp+TAB+JACSIZE*4]
        lea     rsi, [rsp+TAB+JACSIZE*3]
        lea     rdx, [rsp+TAB]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        lea     rdi, [rsp+TAB+JACSIZE*5]
        lea     rsi, [rsp+TAB+JACSIZE*2]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rdi, [rsp+TAB+JACSIZE*6]
        lea     rsi, [rsp+TAB+JACSIZE*5]
        lea     rdx, [rsp+TAB]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        lea     rdi, [rsp+TAB+JACSIZE*7]
        lea     rsi, [rsp+TAB+JACSIZE*3]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rdi, [rsp+TAB+JACSIZE*8]
        lea     rsi, [rsp+TAB+JACSIZE*7]
        lea     rdx, [rsp+TAB]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        lea     rdi, [rsp+TAB+JACSIZE*9]
        lea     rsi, [rsp+TAB+JACSIZE*4]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rdi, [rsp+TAB+JACSIZE*10]
        lea     rsi, [rsp+TAB+JACSIZE*9]
        lea     rdx, [rsp+TAB]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        lea     rdi, [rsp+TAB+JACSIZE*11]
        lea     rsi, [rsp+TAB+JACSIZE*5]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rdi, [rsp+TAB+JACSIZE*12]
        lea     rsi, [rsp+TAB+JACSIZE*11]
        lea     rdx, [rsp+TAB]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        lea     rdi, [rsp+TAB+JACSIZE*13]
        lea     rsi, [rsp+TAB+JACSIZE*6]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rdi, [rsp+TAB+JACSIZE*14]
        lea     rsi, [rsp+TAB+JACSIZE*13]
        lea     rdx, [rsp+TAB]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjadd)

        lea     rdi, [rsp+TAB+JACSIZE*15]
        lea     rsi, [rsp+TAB+JACSIZE*7]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

// Add the recoding constant sum_i(16 * 32^i) to the scalar to allow signed
// digits. The digits of the constant, in lowest-to-highest order, are as
// follows; they are generated dynamically to use fewer large constant loads.
//
// 0x0842108421084210
// 0x1084210842108421
// 0x2108421084210842
// 0x4210842108421084
// 0x8421084210842108
// 0x0842108421084210

        mov     rax, 0x1084210842108421
        mov     rcx, rax
        shr     rax, 1
        mov     r8, [rsp+SCALARB]
        add     r8, rax
        mov     r9, [rsp+SCALARB+8]
        adc     r9, rcx
        lea     rcx, [rcx+rcx]
        mov     r10, [rsp+SCALARB+16]
        adc     r10, rcx
        lea     rcx, [rcx+rcx]
        mov     r11, [rsp+SCALARB+24]
        adc     r11, rcx
        lea     rcx, [rcx+rcx]
        mov     r12, [rsp+SCALARB+32]
        adc     r12, rcx
        mov     r13, [rsp+SCALARB+40]
        adc     r13, rax
        sbb     rdi, rdi
        neg     rdi

// Record the top bitfield in rdi then shift the whole scalar left 4 bits
// to align the top of the next bitfield with the MSB (bits 379..383).

        shld    rdi, r13, 4
        shld    r13, r12, 4
        shld    r12, r11, 4
        shld    r11, r10, 4
        shld    r10, r9, 4
        shld    r9, r8, 4
        shl     r8, 4

        mov     [rsp+SCALARB], r8
        mov     [rsp+SCALARB+8], r9
        mov     [rsp+SCALARB+16], r10
        mov     [rsp+SCALARB+24], r11
        mov     [rsp+SCALARB+32], r12
        mov     [rsp+SCALARB+40], r13

// Initialize the accumulator to the corresponding entry using constant-time
// lookup in the table. This top digit, uniquely, is not recoded so there is
// no sign adjustment to make. On the x86 integer side we don't have enough
// registers to hold all the fields; this could be better done with SIMD
// registers anyway. So we do x and z coordinates in one sweep, y in another.
// This is done from the Jacobian table, before its conversion below.

        xor     eax, eax
        xor     ebx, ebx
        xor     ecx, ecx
        xor     edx, edx
        xor     r8d, r8d
        xor     r9d, r9d
        xor     r10d, r10d
        xor     r11d, r11d
        xor     r12d, r12d
        xor     r13d, r13d
        xor     r14d, r14d
        xor     r15d, r15d

        selectblock_xz(1)
        selectblock_xz(2)
        selectblock_xz(3)
        selectblock_xz(4)
        selectblock_xz(5)
        selectblock_xz(6)
        selectblock_xz(7)
        selectblock_xz(8)
        selectblock_xz(9)
        selectblock_xz(10)
        selectblock_xz(11)
        selectblock_xz(12)
        selectblock_xz(13)
        selectblock_xz(14)
        selectblock_xz(15)
        selectblock_xz(16)

        mov      [rsp+ACC], rax
        mov      [rsp+ACC+8], rbx
        mov      [rsp+ACC+16], rcx
        mov      [rsp+ACC+24], rdx
        mov      [rsp+ACC+32], r8
        mov      [rsp+ACC+40], r9
        mov      [rsp+ACC+96], r10
        mov      [rsp+ACC+104], r11
        mov      [rsp+ACC+112], r12
        mov      [rsp+ACC+120], r13
        mov      [rsp+ACC+128], r14
        mov      [rsp+ACC+136], r15

        xor     eax, eax
        xor     ebx, ebx
        xor     ecx, ecx
        xor     edx, edx
        xor     r8d, r8d
        xor     r9d, r9d

        selectblock_y(1)
        selectblock_y(2)
        selectblock_y(3)
        selectblock_y(4)
        selectblock_y(5)
        selectblock_y(6)
        selectblock_y(7)
        selectblock_y(8)
        selectblock_y(9)
        selectblock_y(10)
        selectblock_y(11)
        selectblock_y(12)
        selectblock_y(13)
        selectblock_y(14)
        selectblock_y(15)
        selectblock_y(16)

        mov      [rsp+ACC+48], rax
        mov      [rsp+ACC+56], rbx
        mov      [rsp+ACC+64], rcx
        mov      [rsp+ACC+72], rdx
        mov      [rsp+ACC+80], r8
        mov      [rsp+ACC+88], r9

// Convert the table entries to affine form with a single modular inversion
// (Montgomery's simultaneous inversion trick). If P is not the point at
// infinity it has prime order n_384, so all the table entries are finite and
// all their z coordinates are nonzero. If P is the point at infinity the
// affine table is garbage, but that case is detected and fixed at the end.
//
// First compute the prefix products z_0 * ... * z_k for k = 1, ..., 15
// (Montgomery multiplications modulo p_384 throughout).

        lea     rdi, [rsp+PRODZ]
        lea     rsi, [rsp+TAB+2*NUMSIZE]
        lea     rdx, [rsp+TAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*1]
        lea     rsi, [rsp+PRODZ]
        lea     rdx, [rsp+TAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*2]
        lea     rsi, [rsp+PRODZ+NUMSIZE*1]
        lea     rdx, [rsp+TAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*3]
        lea     rsi, [rsp+PRODZ+NUMSIZE*2]
        lea     rdx, [rsp+TAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*4]
        lea     rsi, [rsp+PRODZ+NUMSIZE*3]
        lea     rdx, [rsp+TAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*5]
        lea     rsi, [rsp+PRODZ+NUMSIZE*4]
        lea     rdx, [rsp+TAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*6]
        lea     rsi, [rsp+PRODZ+NUMSIZE*5]
        lea     rdx, [rsp+TAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*7]
        lea     rsi, [rsp+PRODZ+NUMSIZE*6]
        lea     rdx, [rsp+TAB+JACSIZE*8+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*8]
        lea     rsi, [rsp+PRODZ+NUMSIZE*7]
        lea     rdx, [rsp+TAB+JACSIZE*9+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*9]
        lea     rsi, [rsp+PRODZ+NUMSIZE*8]
        lea     rdx, [rsp+TAB+JACSIZE*10+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*10]
        lea     rsi, [rsp+PRODZ+NUMSIZE*9]
        lea     rdx, [rsp+TAB+JACSIZE*11+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*11]
        lea     rsi, [rsp+PRODZ+NUMSIZE*10]
        lea     rdx, [rsp+TAB+JACSIZE*12+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*12]
        lea     rsi, [rsp+PRODZ+NUMSIZE*11]
        lea     rdx, [rsp+TAB+JACSIZE*13+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*13]
        lea     rsi, [rsp+PRODZ+NUMSIZE*12]
        lea     rdx, [rsp+TAB+JACSIZE*14+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*14]
        lea     rsi, [rsp+PRODZ+NUMSIZE*13]
        lea     rdx, [rsp+TAB+JACSIZE*15+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Invert the full product

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+PRODZ+NUMSIZE*14]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montinv_p384)

// Now for k = 15, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert tab[k] in place, x := x / z_k^2, y := y / z_k^3.
// Finally convert tab[0] the same way using invp = 1 / z_0.

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*13]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*15+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[15]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*15]
        lea     rsi, [rsp+TAB+JACSIZE*15]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*15+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*15+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*12]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*14+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[14]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*14]
        lea     rsi, [rsp+TAB+JACSIZE*14]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*14+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*14+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*11]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*13+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[13]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*13]
        lea     rsi, [rsp+TAB+JACSIZE*13]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*13+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*13+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*10]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*12+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[12]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*12]
        lea     rsi, [rsp+TAB+JACSIZE*12]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*12+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*12+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*9]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*11+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[11]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*11]
        lea     rsi, [rsp+TAB+JACSIZE*11]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*11+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*11+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*8]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*10+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[10]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*10]
        lea     rsi, [rsp+TAB+JACSIZE*10]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*10+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*10+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*7]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*9+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[9]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*9]
        lea     rsi, [rsp+TAB+JACSIZE*9]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*9+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*9+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*6]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*8+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[8]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*8]
        lea     rsi, [rsp+TAB+JACSIZE*8]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*8+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*8+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*5]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[7]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*7]
        lea     rsi, [rsp+TAB+JACSIZE*7]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*7+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*7+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*4]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[6]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*6]
        lea     rsi, [rsp+TAB+JACSIZE*6]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*6+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*6+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[5]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*5]
        lea     rsi, [rsp+TAB+JACSIZE*5]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*5+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*5+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[4]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*4]
        lea     rsi, [rsp+TAB+JACSIZE*4]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*4+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*4+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*1]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[3]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*3]
        lea     rsi, [rsp+TAB+JACSIZE*3]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*3+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*3+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[2]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*2]
        lea     rsi, [rsp+TAB+JACSIZE*2]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*2+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*2+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+TAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[1]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*1]
        lea     rsi, [rsp+TAB+JACSIZE*1]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+JACSIZE*1+NUMSIZE]
        lea     rsi, [rsp+TAB+JACSIZE*1+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Convert tab[0]

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB]
        lea     rsi, [rsp+TAB]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

        lea     rdi, [rsp+TAB+NUMSIZE]
        lea     rsi, [rsp+TAB+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmul_alt_bignum_montmul_p384)

// Main loop over size-5 bitfields: double 5 times then add signed digit
// At each stage we shift the scalar left by 5 bits so we can simply pick
// the top 5 bits as the bitfield, saving some fiddle over indexing.

        mov     ebp, 380

Lp384_montjscalarmul_alt_mainloop:
        sub     rbp, 5

        lea     rsi, [rsp+ACC]
        lea     rdi, [rsp+ACC]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rsi, [rsp+ACC]
        lea     rdi, [rsp+ACC]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rsi, [rsp+ACC]
        lea     rdi, [rsp+ACC]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rsi, [rsp+ACC]
        lea     rdi, [rsp+ACC]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

        lea     rsi, [rsp+ACC]
        lea     rdi, [rsp+ACC]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjdouble)

// Choose the bitfield and adjust it to sign and magnitude

        mov     r8, [rsp+SCALARB]
        mov     r9, [rsp+SCALARB+8]
        mov     r10, [rsp+SCALARB+16]
        mov     r11, [rsp+SCALARB+24]
        mov     r12, [rsp+SCALARB+32]
        mov     r13, [rsp+SCALARB+40]

        mov     rdi, r13
        shr     rdi, 59
        shld    r13, r12, 5
        shld    r12, r11, 5
        shld    r11, r10, 5
        shld    r10, r9, 5
        shld    r9, r8, 5
        shl     r8, 5

        mov     [rsp+SCALARB], r8
        mov     [rsp+SCALARB+8], r9
        mov     [rsp+SCALARB+16], r10
        mov     [rsp+SCALARB+24], r11
        mov     [rsp+SCALARB+32], r12
        mov     [rsp+SCALARB+40], r13

        sub     rdi, 16
        sbb     rsi, rsi        // rsi = sign of digit (-1 = negative)
        xor     rdi, rsi
        sub     rdi, rsi        // rdi = absolute value of digit

// Conditionally select the affine table entry tab[i-1] = i * P in constant
// time; for a zero digit this gives x = y = 0 (not a point on the curve).

        xor     eax, eax
        xor     ebx, ebx
        xor     ecx, ecx
        xor     edx, edx
        xor     r8d, r8d
        xor     r9d, r9d
        xor     r10d, r10d
        xor     r11d, r11d
        xor     r12d, r12d
        xor     r13d, r13d
        xor     r14d, r14d
        xor     r15d, r15d

        selectblock_xy(1)
        selectblock_xy(2)
        selectblock_xy(3)
        selectblock_xy(4)
        selectblock_xy(5)
        selectblock_xy(6)
        selectblock_xy(7)
        selectblock_xy(8)
        selectblock_xy(9)
        selectblock_xy(10)
        selectblock_xy(11)
        selectblock_xy(12)
        selectblock_xy(13)
        selectblock_xy(14)
        selectblock_xy(15)
        selectblock_xy(16)

// Store it to "tabent" with the y coordinate optionally negated.
// This is done carefully to give coordinates < p_384 even in
// the degenerate case y = 0 (when the digit is zero).
// The digits of the prime p_384 are generated dynamically from
// the zeroth via not/lea to reduce the number of constant loads.

        mov      [rsp+TABENT], rax
        mov      [rsp+TABENT+8], rbx
        mov      [rsp+TABENT+16], rcx
        mov      [rsp+TABENT+24], rdx
        mov      [rsp+TABENT+32], r8
        mov      [rsp+TABENT+40], r9

        mov     rax, r10
        or      rax, r11
        mov     rbx, r12
        or      rbx, r13
        mov     rcx, r14
        or      rcx, r15
        or      rax, rbx
        or      rax, rcx
        cmovz   rsi, rax

        mov     eax, 0xffffffff
        mov     rbx, rax
        not     rbx
        lea     rdx, [rax+rbx]
        sub     rax, r10
        lea     rcx, [rdx-1]
        sbb     rbx, r11
        mov     r8, rdx
        sbb     rcx, r12
        sbb     rdx, r13
        mov     r9, r8
        sbb     r8, r14
        sbb     r9, r15

        test    rsi, rsi
        cmovnz  r10, rax
        cmovnz  r11, rbx
        cmovnz  r12, rcx
        cmovnz  r13, rdx
        cmovnz  r14, r8
        cmovnz  r15, r9

        mov      [rsp+TABENT+48], r10
        mov      [rsp+TABENT+56], r11
        mov      [rsp+TABENT+64], r12
        mov      [rsp+TABENT+72], r13
        mov      [rsp+TABENT+80], r14
        mov      [rsp+TABENT+88], r15

// Add the entry to the accumulator with a mixed addition, putting the
// result in "tabent", then take that as the new accumulator unless the
// digit was zero, in which case the accumulator is left unchanged. The
// digit is kept in rbx, which the mixed addition preserves.

        mov     rbx, rdi
        lea     rdx, [rsp+TABENT]
        lea     rsi, [rsp+ACC]
        lea     rdi, [rsp+TABENT]
        CFI_CALL(Lp384_montjscalarmul_alt_p384_montjmixadd)

        test    rbx, rbx
        mov     rax, [rsp+ACC]
        cmovnz  rax, [rsp+TABENT]
        mov     [rsp+ACC], rax
        mov     rax, [rsp+ACC+8]
        cmovnz  rax, [rsp+TABENT+8]
        mov     [rsp+ACC+8], rax
        mov     rax, [rsp+ACC+16]
        cmovnz  rax, [rsp+TABENT+16]
        mov     [rsp+ACC+16], rax
        mov     rax, [rsp+ACC+24]
        cmovnz  rax, [rsp+TABENT+24]
        mov     [rsp+ACC+24], rax
        mov     rax, [rsp+ACC+32]
        cmovnz  rax, [rsp+TABENT+32]
        mov     [rsp+ACC+32], rax
        mov     rax, [rsp+ACC+40]
        cmovnz  rax, [rsp+TABENT+40]
        mov     [rsp+ACC+40], rax
        mov     rax, [rsp+ACC+48]
        cmovnz  rax, [rsp+TABENT+48]
        mov     [rsp+ACC+48], rax
        mov     rax, [rsp+ACC+56]
        cmovnz  rax, [rsp+TABENT+56]
        mov     [rsp+ACC+56], rax
        mov     rax, [rsp+ACC+64]
        cmovnz  rax, [rsp+TABENT+64]
        mov     [rsp+ACC+64], rax
        mov     rax, [rsp+ACC+72]
        cmovnz  rax, [rsp+TABENT+72]
        mov     [rsp+ACC+72], rax
        mov     rax, [rsp+ACC+80]
        cmovnz  rax, [rsp+TABENT+80]
        mov     [rsp+ACC+80], rax
        mov     rax, [rsp+ACC+88]
        cmovnz  rax, [rsp+TABENT+88]
        mov     [rsp+ACC+88], rax
        mov     rax, [rsp+ACC+96]
        cmovnz  rax, [rsp+TABENT+96]
        mov     [rsp+ACC+96], rax
        mov     rax, [rsp+ACC+104]
        cmovnz  rax, [rsp+TABENT+104]
        mov     [rsp+ACC+104], rax
        mov     rax, [rsp+ACC+112]
        cmovnz  rax, [rsp+TABENT+112]
        mov     [rsp+ACC+112], rax
        mov     rax, [rsp+ACC+120]
        cmovnz  rax, [rsp+TABENT+120]
        mov     [rsp+ACC+120], rax
        mov     rax, [rsp+ACC+128]
        cmovnz  rax, [rsp+TABENT+128]
        mov     [rsp+ACC+128], rax
        mov     rax, [rsp+ACC+136]
        cmovnz  rax, [rsp+TABENT+136]
        mov     [rsp+ACC+136], rax

        test    rbp, rbp
        jne     Lp384_montjscalarmul_alt_mainloop

// That's the end of the main loop, and we just need to copy the result
// in "acc" to the output. However, if the input point was the point at
// infinity (z = 0, still intact in tab[0]) the affine table was garbage,
// so in that case return the point at infinity, all coordinates zero.

        mov     rax, [rsp+TAB+96]
        or      rax, [rsp+TAB+104]
        or      rax, [rsp+TAB+112]
        or      rax, [rsp+TAB+120]
        or      rax, [rsp+TAB+128]
        or      rax, [rsp+TAB+136]

        mov     rdi, res
        mov     rcx, [rsp+ACC]
        cmovz   rcx, rax
        mov     [rdi], rcx
        mov     rcx, [rsp+ACC+8]
        cmovz   rcx, rax
        mov     [rdi+8], rcx
        mov     rcx, [rsp+ACC+16]
        cmovz   rcx, rax
        mov     [rdi+16], rcx
        mov     rcx, [rsp+ACC+24]
        cmovz   rcx, rax
        mov     [rdi+24], rcx
        mov     rcx, [rsp+ACC+32]
        cmovz   rcx, rax
        mov     [rdi+32], rcx
        mov     rcx, [rsp+ACC+40]
        cmovz   rcx, rax
        mov     [rdi+40], rcx
        mov     rcx, [rsp+ACC+48]
        cmovz   rcx, rax
        mov     [rdi+48], rcx
        mov     rcx, [rsp+ACC+56]
        cmovz   rcx, rax
        mov     [rdi+56], rcx
        mov     rcx, [rsp+ACC+64]
        cmovz   rcx, rax
        mov     [rdi+64], rcx
        mov     rcx, [rsp+ACC+72]
        cmovz   rcx, rax
        mov     [rdi+72], rcx
        mov     rcx, [rsp+ACC+80]
        cmovz   rcx, rax
        mov     [rdi+80], rcx
        mov     rcx, [rsp+ACC+88]
        cmovz   rcx, rax
        mov     [rdi+88], rcx
        mov     rcx, [rsp+ACC+96]
        cmovz   rcx, rax
        mov     [rdi+96], rcx
        mov     rcx, [rsp+ACC+104]
        cmovz   rcx, rax
        mov     [rdi+104], rcx
        mov     rcx, [rsp+ACC+112]
        cmovz   rcx, rax
        mov     [rdi+112], rcx
        mov     rcx, [rsp+ACC+120]
        cmovz   rcx, rax
        mov     [rdi+120], rcx
        mov     rcx, [rsp+ACC+128]
        cmovz   rcx, rax
        mov     [rdi+128], rcx
        mov     rcx, [rsp+ACC+136]
        cmovz   rcx, rax
        mov     [rdi+136], rcx

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(rbx)
        CFI_POP(rbp)
        CFI_POP(r12)
        CFI_POP(r13)
        CFI_POP(r14)
        CFI_POP(r15)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmul_alt)
#endif

// Local copies of subroutines, complete clones at the moment

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjadd)

Lp384_montjscalarmul_alt_p384_montjadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(352)
        mov     [rsp+0x150], rsi
        mov     [rsp+0x158], rdx
        mov     rbx, [rsi+0x60]
        mov     rax, [rsi+0x68]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsi+0x78]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsi+0x88]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsi+0x70]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x68]
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsi+0x80]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x70]
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsi+0x60]
        mul     rax
        mov     [rsp], r8
        mov     r8, rax
        mov     rax, [rsi+0x68]
        mov     [rsp+0x8], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x70]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x78]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x8]
        adc     rdx, [rsp]
        mov     rbp, rax
        mov     rsi, rdx
        mov     [rsp], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rsi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rsi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rsi, r13
        mov     [rsp], r14
        mov     [rsp+0x8], r15
        mov     [rsp+0x10], rcx
        mov     [rsp+0x18], rbx
        mov     [rsp+0x20], rbp
        mov     [rsp+0x28], rsi
        mov     rsi, [rsp+0x158]
        mov     rbx, [rsi+0x60]
        mov     rax, [rsi+0x68]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsi+0x78]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsi+0x88]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsi+0x70]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x68]
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsi+0x80]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x70]
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsi+0x60]
        mul     rax
        mov     [rsp+0xf0], r8
        mov     r8, rax
        mov     rax, [rsi+0x68]
        mov     [rsp+0xf8], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x70]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x78]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0xf8]
        adc     rdx, [rsp+0xf0]
        mov     rbp, rax
        mov     rsi, rdx
        mov     [rsp+0xf0], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp+0xf0]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rsi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rsi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rsi, r13
        mov     [rsp+0xf0], r14
        mov     [rsp+0xf8], r15
        mov     [rsp+0x100], rcx
        mov     [rsp+0x108], rbx
        mov     [rsp+0x110], rbp
        mov     [rsp+0x118], rsi
        mov     rsi, [rsp+0x150]
        mov     rcx, [rsp+0x158]
        mov     rbx, [rsi+0x30]
        mov     rax, [rcx+0x60]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rcx+0x68]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rcx+0x70]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rcx+0x78]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rcx+0x80]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rcx+0x88]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsi+0x38]
        mov     rax, [rcx+0x60]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rcx+0x68]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rcx+0x70]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rcx+0x78]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rcx+0x80]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rcx+0x88]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsi+0x40]
        mov     rax, [rcx+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rcx+0x68]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rcx+0x70]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rcx+0x78]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rcx+0x80]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rcx+0x88]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsi+0x48]
        mov     rax, [rcx+0x60]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rcx+0x68]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rcx+0x70]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rcx+0x78]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rcx+0x80]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rcx+0x88]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsi+0x50]
        mov     rax, [rcx+0x60]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rcx+0x68]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rcx+0x70]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rcx+0x78]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rcx+0x80]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rcx+0x88]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsi+0x58]
        mov     rax, [rcx+0x60]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rcx+0x68]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rcx+0x70]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rcx+0x78]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rcx+0x80]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rcx+0x88]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x120], r14
        mov     [rsp+0x128], r15
        mov     [rsp+0x130], r8
        mov     [rsp+0x138], r9
        mov     [rsp+0x140], r10
        mov     [rsp+0x148], r11
        mov     rsi, [rsp+0x150]
        mov     rcx, [rsp+0x158]
        mov     rbx, [rcx+0x30]
        mov     rax, [rsi+0x60]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsi+0x68]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x70]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsi+0x78]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsi+0x80]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsi+0x88]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rcx+0x38]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rcx+0x40]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rcx+0x48]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rcx+0x50]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rcx+0x58]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x30], r14
        mov     [rsp+0x38], r15
        mov     [rsp+0x40], r8
        mov     [rsp+0x48], r9
        mov     [rsp+0x50], r10
        mov     [rsp+0x58], r11
        mov     rcx, [rsp+0x158]
        mov     rbx, [rcx]
        mov     rax, [rsp]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x10]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x18]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x20]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x28]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rcx+0x8]
        mov     rax, [rsp]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rcx+0x10]
        mov     rax, [rsp]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rcx+0x18]
        mov     rax, [rsp]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rcx+0x20]
        mov     rax, [rsp]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rcx+0x28]
        mov     rax, [rsp]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x60], r14
        mov     [rsp+0x68], r15
        mov     [rsp+0x70], r8
        mov     [rsp+0x78], r9
        mov     [rsp+0x80], r10
        mov     [rsp+0x88], r11
        mov     rsi, [rsp+0x150]
        mov     rbx, [rsi]
        mov     rax, [rsp+0xf0]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0xf8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x100]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x110]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsi+0x8]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsi+0x10]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsi+0x18]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsi+0x20]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsi+0x28]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], r8
        mov     [rsp+0xd8], r9
        mov     [rsp+0xe0], r10
        mov     [rsp+0xe8], r11
        mov     rbx, [rsp+0x30]
        mov     rax, [rsp]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x10]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x18]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x20]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x28]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0x38]
        mov     rax, [rsp]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0x40]
        mov     rax, [rsp]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0x48]
        mov     rax, [rsp]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0x50]
        mov     rax, [rsp]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0x58]
        mov     rax, [rsp]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x30], r14
        mov     [rsp+0x38], r15
        mov     [rsp+0x40], r8
        mov     [rsp+0x48], r9
        mov     [rsp+0x50], r10
        mov     [rsp+0x58], r11
        mov     rbx, [rsp+0x120]
        mov     rax, [rsp+0xf0]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0xf8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x100]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x110]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0x128]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0x130]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0x138]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0x140]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0x148]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x120], r14
        mov     [rsp+0x128], r15
        mov     [rsp+0x130], r8
        mov     [rsp+0x138], r9
        mov     [rsp+0x140], r10
        mov     [rsp+0x148], r11
        mov     rax, [rsp+0x60]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0x68]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x70]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x78]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x80]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x88]
        sbb     r11, [rsp+0xe8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0xf0], rax
        sbb     rdx, rcx
        mov     [rsp+0xf8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x100], r8
        sbb     r9, 0x0
        mov     [rsp+0x108], r9
        sbb     r10, 0x0
        mov     [rsp+0x110], r10
        sbb     r11, 0x0
        mov     [rsp+0x118], r11
        mov     rax, [rsp+0x30]
        sub     rax, [rsp+0x120]
        mov     rdx, [rsp+0x38]
        sbb     rdx, [rsp+0x128]
        mov     r8, [rsp+0x40]
        sbb     r8, [rsp+0x130]
        mov     r9, [rsp+0x48]
        sbb     r9, [rsp+0x138]
        mov     r10, [rsp+0x50]
        sbb     r10, [rsp+0x140]
        mov     r11, [rsp+0x58]
        sbb     r11, [rsp+0x148]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0x30], rax
        sbb     rdx, rcx
        mov     [rsp+0x38], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x40], r8
        sbb     r9, 0x0
        mov     [rsp+0x48], r9
        sbb     r10, 0x0
        mov     [rsp+0x50], r10
        sbb     r11, 0x0
        mov     [rsp+0x58], r11
        mov     rbx, [rsp+0xf0]
        mov     rax, [rsp+0xf8]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x110]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsp+0x100]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0xf8]
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsp+0x110]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x100]
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x118]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x118]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsp+0xf0]
        mul     rax
        mov     [rsp+0x90], r8
        mov     r8, rax
        mov     rax, [rsp+0xf8]
        mov     [rsp+0x98], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x100]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x108]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x98]
        adc     rdx, [rsp+0x90]
        mov     rbp, rax
        mov     rsi, rdx
        mov     [rsp+0x90], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp+0x90]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rsi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rsi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rsi, r13
        mov     [rsp+0x90], r14
        mov     [rsp+0x98], r15
        mov     [rsp+0xa0], rcx
        mov     [rsp+0xa8], rbx
        mov     [rsp+0xb0], rbp
        mov     [rsp+0xb8], rsi
        mov     rbx, [rsp+0x30]
        mov     rax, [rsp+0x38]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x48]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x58]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x50]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsp+0x40]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x38]
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsp+0x50]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x40]
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x58]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x58]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsp+0x30]
        mul     rax
        mov     [rsp], r8
        mov     r8, rax
        mov     rax, [rsp+0x38]
        mov     [rsp+0x8], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x40]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x48]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x8]
        adc     rdx, [rsp]
        mov     rbp, rax
        mov     rsi, rdx
        mov     [rsp], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rsi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rsi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rsi, r13
        mov     [rsp], r14
        mov     [rsp+0x8], r15
        mov     [rsp+0x10], rcx
        mov     [rsp+0x18], rbx
        mov     [rsp+0x20], rbp
        mov     [rsp+0x28], rsi
        mov     rbx, [rsp+0xc0]
        mov     rax, [rsp+0x90]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x98]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0xa0]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0xa8]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0xb0]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0xb8]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0xc8]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0xd0]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0xd8]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0xe0]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0xe8]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], r8
        mov     [rsp+0xd8], r9
        mov     [rsp+0xe0], r10
        mov     [rsp+0xe8], r11
        mov     rbx, [rsp+0x60]
        mov     rax, [rsp+0x90]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x98]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0xa0]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0xa8]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0xb0]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0xb8]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0x68]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0x70]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0x78]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0x80]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0x88]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x60], r14
        mov     [rsp+0x68], r15
        mov     [rsp+0x70], r8
        mov     [rsp+0x78], r9
        mov     [rsp+0x80], r10
        mov     [rsp+0x88], r11
        mov     rax, [rsp]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0xe8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp], rax
        sbb     rdx, rcx
        mov     [rsp+0x8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        mov     rax, [rsp+0x60]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0x68]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x70]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x78]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x80]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x88]
        sbb     r11, [rsp+0xe8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0x90], rax
        sbb     rdx, rcx
        mov     [rsp+0x98], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0xa0], r8
        sbb     r9, 0x0
        mov     [rsp+0xa8], r9
        sbb     r10, 0x0
        mov     [rsp+0xb0], r10
        sbb     r11, 0x0
        mov     [rsp+0xb8], r11
        mov     rsi, [rsp+0x150]
        mov     rbx, [rsi+0x60]
        mov     rax, [rsp+0xf0]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0xf8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x100]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x110]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsi+0x68]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsi+0x70]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsi+0x78]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsi+0x80]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsi+0x88]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xf0], r14
        mov     [rsp+0xf8], r15
        mov     [rsp+0x100], r8
        mov     [rsp+0x108], r9
        mov     [rsp+0x110], r10
        mov     [rsp+0x118], r11
        mov     rax, [rsp]
        sub     rax, [rsp+0x60]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x68]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x70]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x78]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x80]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x88]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp], rax
        sbb     rdx, rcx
        mov     [rsp+0x8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        mov     rax, [rsp+0xc0]
        sub     rax, [rsp]
        mov     rdx, [rsp+0xc8]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsp+0xd0]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0xd8]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsp+0xe0]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsp+0xe8]
        sbb     r11, [rsp+0x28]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0xc0], rax
        sbb     rdx, rcx
        mov     [rsp+0xc8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0xd0], r8
        sbb     r9, 0x0
        mov     [rsp+0xd8], r9
        sbb     r10, 0x0
        mov     [rsp+0xe0], r10
        sbb     r11, 0x0
        mov     [rsp+0xe8], r11
        mov     rbx, [rsp+0x120]
        mov     rax, [rsp+0x90]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x98]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0xa0]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0xa8]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0xb0]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0xb8]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0x128]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0x130]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0x138]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0x140]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0x148]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x90], r14
        mov     [rsp+0x98], r15
        mov     [rsp+0xa0], r8
        mov     [rsp+0xa8], r9
        mov     [rsp+0xb0], r10
        mov     [rsp+0xb8], r11
        mov     rcx, [rsp+0x158]
        mov     rbx, [rcx+0x60]
        mov     rax, [rsp+0xf0]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0xf8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x100]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x110]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rcx+0x68]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rcx+0x70]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rcx+0x78]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rcx+0x80]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rcx+0x88]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xf0], r14
        mov     [rsp+0xf8], r15
        mov     [rsp+0x100], r8
        mov     [rsp+0x108], r9
        mov     [rsp+0x110], r10
        mov     [rsp+0x118], r11
        mov     rbx, [rsp+0xc0]
        mov     rax, [rsp+0x30]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x38]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x40]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x48]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x50]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x58]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0xc8]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0xd0]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0xd8]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0xe0]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0xe8]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], r8
        mov     [rsp+0xd8], r9
        mov     [rsp+0xe0], r10
        mov     [rsp+0xe8], r11
        mov     rax, [rsp+0xc0]
        sub     rax, [rsp+0x90]
        mov     rdx, [rsp+0xc8]
        sbb     rdx, [rsp+0x98]
        mov     r8, [rsp+0xd0]
        sbb     r8, [rsp+0xa0]
        mov     r9, [rsp+0xd8]
        sbb     r9, [rsp+0xa8]
        mov     r10, [rsp+0xe0]
        sbb     r10, [rsp+0xb0]
        mov     r11, [rsp+0xe8]
        sbb     r11, [rsp+0xb8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0xc0], rax
        sbb     rdx, rcx
        mov     [rsp+0xc8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0xd0], r8
        sbb     r9, 0x0
        mov     [rsp+0xd8], r9
        sbb     r10, 0x0
        mov     [rsp+0xe0], r10
        sbb     r11, 0x0
        mov     [rsp+0xe8], r11
        mov     rcx, [rsp+0x158]
        mov     r8, [rcx+0x60]
        mov     r9, [rcx+0x68]
        mov     r10, [rcx+0x70]
        mov     r11, [rcx+0x78]
        mov     rbx, [rcx+0x80]
        mov     rbp, [rcx+0x88]
        mov     rax, r8
        mov     rdx, r9
        or      rax, r10
        or      rdx, r11
        or      rax, rbx
        or      rdx, rbp
        or      rax, rdx
        neg     rax
        sbb     rax, rax
        mov     rsi, [rsp+0x150]
        mov     r12, [rsi+0x60]
        mov     r13, [rsi+0x68]
        mov     r14, [rsi+0x70]
        mov     r15, [rsi+0x78]
        mov     rdx, [rsi+0x80]
        mov     rcx, [rsi+0x88]
        cmove   r8, r12
        cmove   r9, r13
        cmove   r10, r14
        cmove   r11, r15
        cmove   rbx, rdx
        cmove   rbp, rcx
        or      r12, r13
        or      r14, r15
        or      rdx, rcx
        or      r12, r14
        or      rdx, r12
        neg     rdx
        sbb     rdx, rdx
        cmp     rax, rdx
        cmove   r8, [rsp+0xf0]
        cmove   r9, [rsp+0xf8]
        cmove   r10, [rsp+0x100]
        cmove   r11, [rsp+0x108]
        cmove   rbx, [rsp+0x110]
        cmove   rbp, [rsp+0x118]
        mov     [rsp+0xf0], r8
        mov     [rsp+0xf8], r9
        mov     [rsp+0x100], r10
        mov     [rsp+0x108], r11
        mov     [rsp+0x110], rbx
        mov     [rsp+0x118], rbp
        mov     rcx, [rsp+0x158]
        mov     rsi, [rsp+0x150]
        mov     r8, [rsp]
        cmovb   r8, [rsi]
        cmova   r8, [rcx]
        mov     r9, [rsp+0x8]
        cmovb   r9, [rsi+0x8]
        cmova   r9, [rcx+0x8]
        mov     r10, [rsp+0x10]
        cmovb   r10, [rsi+0x10]
        cmova   r10, [rcx+0x10]
        mov     r11, [rsp+0x18]
        cmovb   r11, [rsi+0x18]
        cmova   r11, [rcx+0x18]
        mov     rbx, [rsp+0x20]
        cmovb   rbx, [rsi+0x20]
        cmova   rbx, [rcx+0x20]
        mov     rbp, [rsp+0x28]
        cmovb   rbp, [rsi+0x28]
        cmova   rbp, [rcx+0x28]
        mov     r12, [rsp+0xc0]
        cmovb   r12, [rsi+0x30]
        cmova   r12, [rcx+0x30]
        mov     r13, [rsp+0xc8]
        cmovb   r13, [rsi+0x38]
        cmova   r13, [rcx+0x38]
        mov     r14, [rsp+0xd0]
        cmovb   r14, [rsi+0x40]
        cmova   r14, [rcx+0x40]
        mov     r15, [rsp+0xd8]
        cmovb   r15, [rsi+0x48]
        cmova   r15, [rcx+0x48]
        mov     rdx, [rsp+0xe0]
        cmovb   rdx, [rsi+0x50]
        cmova   rdx, [rcx+0x50]
        mov     rax, [rsp+0xe8]
        cmovb   rax, [rsi+0x58]
        cmova   rax, [rcx+0x58]
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], rbx
        mov     [rdi+0x28], rbp
        mov     r8, [rsp+0xf0]
        mov     r9, [rsp+0xf8]
        mov     r10, [rsp+0x100]
        mov     r11, [rsp+0x108]
        mov     rbx, [rsp+0x110]
        mov     rbp, [rsp+0x118]
        mov     [rdi+0x30], r12
        mov     [rdi+0x38], r13
        mov     [rdi+0x40], r14
        mov     [rdi+0x48], r15
        mov     [rdi+0x50], rdx
        mov     [rdi+0x58], rax
        mov     [rdi+0x60], r8
        mov     [rdi+0x68], r9
        mov     [rdi+0x70], r10
        mov     [rdi+0x78], r11
        mov     [rdi+0x80], rbx
        mov     [rdi+0x88], rbp
        CFI_INC_RSP(352)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjdouble)

Lp384_montjscalarmul_alt_p384_montjdouble:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(344)
        mov     [rsp+0x150], rdi
        mov     rbx, [rsi+0x60]
        mov     rax, [rsi+0x68]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsi+0x78]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsi+0x88]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsi+0x70]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x68]
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsi+0x80]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x70]
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsi+0x60]
        mul     rax
        mov     [rsp], r8
        mov     r8, rax
        mov     rax, [rsi+0x68]
        mov     [rsp+0x8], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x70]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x78]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x8]
        adc     rdx, [rsp]
        mov     rbp, rax
        mov     rdi, rdx
        mov     [rsp], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rdi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rdi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rdi, r13
        mov     [rsp], r14
        mov     [rsp+0x8], r15
        mov     [rsp+0x10], rcx
        mov     [rsp+0x18], rbx
        mov     [rsp+0x20], rbp
        mov     [rsp+0x28], rdi
        mov     rbx, [rsi+0x30]
        mov     rax, [rsi+0x38]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsi+0x48]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsi+0x58]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x50]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsi+0x40]
        mov     rax, [rsi+0x30]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x38]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x38]
        mov     rax, [rsi+0x48]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x50]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x58]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsi+0x50]
        mov     rax, [rsi+0x30]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x40]
        mov     rax, [rsi+0x48]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x50]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x58]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x58]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x58]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsi+0x30]
        mul     rax
        mov     [rsp+0x30], r8
        mov     r8, rax
        mov     rax, [rsi+0x38]
        mov     [rsp+0x38], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x40]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x48]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x50]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x58]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x38]
        adc     rdx, [rsp+0x30]
        mov     rbp, rax
        mov     rdi, rdx
        mov     [rsp+0x30], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp+0x30]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rdi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rdi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rdi, r13
        mov     [rsp+0x30], r14
        mov     [rsp+0x38], r15
        mov     [rsp+0x40], rcx
        mov     [rsp+0x48], rbx
        mov     [rsp+0x50], rbp
        mov     [rsp+0x58], rdi
        mov     rax, [rsi]
        add     rax, [rsp]
        mov     rcx, [rsi+0x8]
        adc     rcx, [rsp+0x8]
        mov     r8, [rsi+0x10]
        adc     r8, [rsp+0x10]
        mov     r9, [rsi+0x18]
        adc     r9, [rsp+0x18]
        mov     r10, [rsi+0x20]
        adc     r10, [rsp+0x20]
        mov     r11, [rsi+0x28]
        adc     r11, [rsp+0x28]
        sbb     rdx, rdx
        mov     ebx, 0x1
        and     rbx, rdx
        mov     ebp, 0xffffffff
        and     rdx, rbp
        xor     rbp, rbp
        sub     rbp, rdx
        add     rax, rbp
        mov     [rsp+0xf0], rax
        adc     rcx, rdx
        mov     [rsp+0xf8], rcx
        adc     r8, rbx
        mov     [rsp+0x100], r8
        adc     r9, 0x0
        mov     [rsp+0x108], r9
        adc     r10, 0x0
        mov     [rsp+0x110], r10
        adc     r11, 0x0
        mov     [rsp+0x118], r11
        mov     rax, [rsi]
        sub     rax, [rsp]
        mov     rdx, [rsi+0x8]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsi+0x10]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsi+0x18]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsi+0x20]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsi+0x28]
        sbb     r11, [rsp+0x28]
        sbb     rcx, rcx
        mov     ebx, 0xffffffff
        and     rcx, rbx
        xor     rbx, rbx
        sub     rbx, rcx
        sub     rax, rbx
        mov     [rsp+0xc0], rax
        sbb     rdx, rcx
        mov     [rsp+0xc8], rdx
        sbb     rax, rax
        and     rcx, rbx
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0xd0], r8
        sbb     r9, 0x0
        mov     [rsp+0xd8], r9
        sbb     r10, 0x0
        mov     [rsp+0xe0], r10
        sbb     r11, 0x0
        mov     [rsp+0xe8], r11
        mov     rbx, [rsp+0xc0]
        mov     rax, [rsp+0xf0]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0xf8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x100]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x110]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0xc8]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0xd0]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0xd8]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0xe0]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0xe8]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x60], r14
        mov     [rsp+0x68], r15
        mov     [rsp+0x70], r8
        mov     [rsp+0x78], r9
        mov     [rsp+0x80], r10
        mov     [rsp+0x88], r11
        mov     rax, [rsi+0x30]
        add     rax, [rsi+0x60]
        mov     rcx, [rsi+0x38]
        adc     rcx, [rsi+0x68]
        mov     r8, [rsi+0x40]
        adc     r8, [rsi+0x70]
        mov     r9, [rsi+0x48]
        adc     r9, [rsi+0x78]
        mov     r10, [rsi+0x50]
        adc     r10, [rsi+0x80]
        mov     r11, [rsi+0x58]
        adc     r11, [rsi+0x88]
        mov     edx, 0x0
        adc     rdx, rdx
        movabs  rbp, 0xffffffff00000001
        add     rax, rbp
        mov     ebp, 0xffffffff
        adc     rcx, rbp
        adc     r8, 0x1
        adc     r9, 0x0
        adc     r10, 0x0
        adc     r11, 0x0
        adc     rdx, 0xffffffffffffffff
        mov     ebx, 0x1
        and     rbx, rdx
        and     rdx, rbp
        xor     rbp, rbp
        sub     rbp, rdx
        sub     rax, rbp
        mov     [rsp+0xf0], rax
        sbb     rcx, rdx
        mov     [rsp+0xf8], rcx
        sbb     r8, rbx
        mov     [rsp+0x100], r8
        sbb     r9, 0x0
        mov     [rsp+0x108], r9
        sbb     r10, 0x0
        mov     [rsp+0x110], r10
        sbb     r11, 0x0
        mov     [rsp+0x118], r11
        mov     rbx, [rsp+0x60]
        mov     rax, [rsp+0x68]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x78]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x88]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x80]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsp+0x70]
        mov     rax, [rsp+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x68]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x68]
        mov     rax, [rsp+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsp+0x80]
        mov     rax, [rsp+0x60]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x70]
        mov     rax, [rsp+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x88]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0x88]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsp+0x60]
        mul     rax
        mov     [rsp+0x120], r8
        mov     r8, rax
        mov     rax, [rsp+0x68]
        mov     [rsp+0x128], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x70]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x78]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x80]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x88]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x128]
        adc     rdx, [rsp+0x120]
        mov     rbp, rax
        mov     rdi, rdx
        mov     [rsp+0x120], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp+0x120]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rdi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rdi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rdi, r13
        mov     [rsp+0x120], r14
        mov     [rsp+0x128], r15
        mov     [rsp+0x130], rcx
        mov     [rsp+0x138], rbx
        mov     [rsp+0x140], rbp
        mov     [rsp+0x148], rdi
        mov     rbx, [rsp+0x30]
        mov     rax, [rsi]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsi+0x8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x10]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsi+0x18]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsi+0x20]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsi+0x28]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0x38]
        mov     rax, [rsi]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0x40]
        mov     rax, [rsi]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0x48]
        mov     rax, [rsi]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0x50]
        mov     rax, [rsi]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0x58]
        mov     rax, [rsi]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x90], r14
        mov     [rsp+0x98], r15
        mov     [rsp+0xa0], r8
        mov     [rsp+0xa8], r9
        mov     [rsp+0xb0], r10
        mov     [rsp+0xb8], r11
        mov     rbx, [rsp+0xf0]
        mov     rax, [rsp+0xf8]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x110]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsp+0x100]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0xf8]
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsp+0x110]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x100]
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x118]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x118]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsp+0xf0]
        mul     rax
        mov     [rsp+0xc0], r8
        mov     r8, rax
        mov     rax, [rsp+0xf8]
        mov     [rsp+0xc8], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x100]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x108]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0xc8]
        adc     rdx, [rsp+0xc0]
        mov     rbp, rax
        mov     rdi, rdx
        mov     [rsp+0xc0], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp+0xc0]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rdi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rdi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rdi, r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], rcx
        mov     [rsp+0xd8], rbx
        mov     [rsp+0xe0], rbp
        mov     [rsp+0xe8], rdi
        movabs  r9, 0xffffffff
        sub     r9, [rsp+0x120]
        movabs  r10, 0xffffffff00000000
        sbb     r10, [rsp+0x128]
        mov     r11, 0xfffffffffffffffe
        sbb     r11, [rsp+0x130]
        mov     r12, 0xffffffffffffffff
        sbb     r12, [rsp+0x138]
        mov     r13, 0xffffffffffffffff
        sbb     r13, [rsp+0x140]
        mov     r14, 0xffffffffffffffff
        sbb     r14, [rsp+0x148]
        mov     rcx, 0x9
        mov     rax, r9
        mul     rcx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, r10
        xor     r10d, r10d
        mul     rcx
        add     r9, rax
        adc     r10, rdx
        mov     rax, r11
        xor     r11d, r11d
        mul     rcx
        add     r10, rax
        adc     r11, rdx
        mov     rax, r12
        xor     r12d, r12d
        mul     rcx
        add     r11, rax
        adc     r12, rdx
        mov     rax, r13
        xor     r13d, r13d
        mul     rcx
        add     r12, rax
        adc     r13, rdx
        mov     rax, r14
        mov     r14d, 0x1
        mul     rcx
        add     r13, rax
        adc     r14, rdx
        mov     ecx, 0xc
        mov     rax, [rsp+0x90]
        mul     rcx
        add     r8, rax
        adc     r9, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x98]
        mul     rcx
        sub     rdx, rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0xa0]
        mul     rcx
        sub     rdx, rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0xa8]
        mul     rcx
        sub     rdx, rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0xb0]
        mul     rcx
        sub     rdx, rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0xb8]
        mul     rcx
        sub     rdx, rbx
        add     r13, rax
        adc     r14, rdx
        movabs  rax, 0xffffffff00000001
        mul     r14
        add     r8, rax
        adc     r9, rdx
        adc     r10, r14
        mov     rax, r14
        sbb     rcx, rcx
        mov     edx, 0xffffffff
        neg     rcx
        mul     rdx
        add     r9, rax
        adc     r10, rdx
        adc     r11, rcx
        adc     r12, 0x0
        adc     r13, 0x0
        sbb     rcx, rcx
        not     rcx
        mov     edx, 0xffffffff
        xor     rax, rax
        and     rdx, rcx
        sub     rax, rdx
        and     rcx, 0x1
        sub     r8, rax
        mov     [rsp+0x120], r8
        sbb     r9, rdx
        mov     [rsp+0x128], r9
        sbb     r10, rcx
        mov     [rsp+0x130], r10
        sbb     r11, 0x0
        mov     [rsp+0x138], r11
        sbb     r12, 0x0
        mov     [rsp+0x140], r12
        sbb     r13, 0x0
        mov     [rsp+0x148], r13
        mov     rax, [rsp+0xc0]
        sub     rax, [rsp]
        mov     rdx, [rsp+0xc8]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsp+0xd0]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0xd8]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsp+0xe0]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsp+0xe8]
        sbb     r11, [rsp+0x28]
        sbb     rcx, rcx
        mov     ebx, 0xffffffff
        and     rcx, rbx
        xor     rbx, rbx
        sub     rbx, rcx
        sub     rax, rbx
        mov     [rsp+0xf0], rax
        sbb     rdx, rcx
        mov     [rsp+0xf8], rdx
        sbb     rax, rax
        and     rcx, rbx
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x100], r8
        sbb     r9, 0x0
        mov     [rsp+0x108], r9
        sbb     r10, 0x0
        mov     [rsp+0x110], r10
        sbb     r11, 0x0
        mov     [rsp+0x118], r11
        mov     rbx, [rsp+0x30]
        mov     rax, [rsp+0x38]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x48]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x58]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x50]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsp+0x40]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x38]
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsp+0x50]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x40]
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x58]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x58]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsp+0x30]
        mul     rax
        mov     [rsp+0xc0], r8
        mov     r8, rax
        mov     rax, [rsp+0x38]
        mov     [rsp+0xc8], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x40]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x48]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0xc8]
        adc     rdx, [rsp+0xc0]
        mov     rbp, rax
        mov     rdi, rdx
        mov     [rsp+0xc0], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp+0xc0]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rdi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rdi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rdi, r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], rcx
        mov     [rsp+0xd8], rbx
        mov     [rsp+0xe0], rbp
        mov     [rsp+0xe8], rdi
        mov     rdi, [rsp+0x150]
        mov     rax, [rsp+0xf0]
        sub     rax, [rsp+0x30]
        mov     rdx, [rsp+0xf8]
        sbb     rdx, [rsp+0x38]
        mov     r8, [rsp+0x100]
        sbb     r8, [rsp+0x40]
        mov     r9, [rsp+0x108]
        sbb     r9, [rsp+0x48]
        mov     r10, [rsp+0x110]
        sbb     r10, [rsp+0x50]
        mov     r11, [rsp+0x118]
        sbb     r11, [rsp+0x58]
        sbb     rcx, rcx
        mov     ebx, 0xffffffff
        and     rcx, rbx
        xor     rbx, rbx
        sub     rbx, rcx
        sub     rax, rbx
        mov     [rdi+0x60], rax
        sbb     rdx, rcx
        mov     [rdi+0x68], rdx
        sbb     rax, rax
        and     rcx, rbx
        neg     rax
        sbb     r8, rcx
        mov     [rdi+0x70], r8
        sbb     r9, 0x0
        mov     [rdi+0x78], r9
        sbb     r10, 0x0
        mov     [rdi+0x80], r10
        sbb     r11, 0x0
        mov     [rdi+0x88], r11
        mov     rbx, [rsp+0x60]
        mov     rax, [rsp+0x120]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x128]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x130]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x138]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x140]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x148]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0x68]
        mov     rax, [rsp+0x120]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x128]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x130]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x138]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x140]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x148]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0x70]
        mov     rax, [rsp+0x120]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x128]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x130]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x138]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x140]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x148]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0x78]
        mov     rax, [rsp+0x120]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x128]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x130]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x138]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x140]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x148]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0x80]
        mov     rax, [rsp+0x120]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x128]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x130]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x138]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x140]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x148]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0x88]
        mov     rax, [rsp+0x120]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x128]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x130]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x138]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x140]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x148]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xf0], r14
        mov     [rsp+0xf8], r15
        mov     [rsp+0x100], r8
        mov     [rsp+0x108], r9
        mov     [rsp+0x110], r10
        mov     [rsp+0x118], r11
        mov     rcx, [rsp+0xb8]
        mov     r13, rcx
        shr     rcx, 0x3e
        mov     r12, [rsp+0xb0]
        shld    r13, r12, 0x2
        mov     r11, [rsp+0xa8]
        shld    r12, r11, 0x2
        mov     r10, [rsp+0xa0]
        shld    r11, r10, 0x2
        mov     r9, [rsp+0x98]
        shld    r10, r9, 0x2
        mov     r8, [rsp+0x90]
        shld    r9, r8, 0x2
        shl     r8, 0x2
        add     rcx, 0x1
        sub     r8, [rsp+0x120]
        sbb     r9, [rsp+0x128]
        sbb     r10, [rsp+0x130]
        sbb     r11, [rsp+0x138]
        sbb     r12, [rsp+0x140]
        sbb     r13, [rsp+0x148]
        sbb     rcx, 0x0
        movabs  rax, 0xffffffff00000001
        mul     rcx
        add     r8, rax
        adc     r9, rdx
        adc     r10, rcx
        mov     rax, rcx
        sbb     rcx, rcx
        mov     edx, 0xffffffff
        neg     rcx
        mul     rdx
        add     r9, rax
        adc     r10, rdx
        adc     r11, rcx
        adc     r12, 0x0
        adc     r13, 0x0
        sbb     rcx, rcx
        not     rcx
        mov     edx, 0xffffffff
        xor     rax, rax
        and     rdx, rcx
        sub     rax, rdx
        and     rcx, 0x1
        sub     r8, rax
        mov     [rdi], r8
        sbb     r9, rdx
        mov     [rdi+0x8], r9
        sbb     r10, rcx
        mov     [rdi+0x10], r10
        sbb     r11, 0x0
        mov     [rdi+0x18], r11
        sbb     r12, 0x0
        mov     [rdi+0x20], r12
        sbb     r13, 0x0
        mov     [rdi+0x28], r13
        movabs  r8, 0xffffffff
        sub     r8, [rsp+0xc0]
        movabs  r9, 0xffffffff00000000
        sbb     r9, [rsp+0xc8]
        mov     r10, 0xfffffffffffffffe
        sbb     r10, [rsp+0xd0]
        mov     r11, 0xffffffffffffffff
        sbb     r11, [rsp+0xd8]
        mov     r12, 0xffffffffffffffff
        sbb     r12, [rsp+0xe0]
        mov     r13, 0xffffffffffffffff
        sbb     r13, [rsp+0xe8]
        mov     r14, r13
        shr     r14, 0x3d
        shld    r13, r12, 0x3
        shld    r12, r11, 0x3
        shld    r11, r10, 0x3
        shld    r10, r9, 0x3
        shld    r9, r8, 0x3
        shl     r8, 0x3
        add     r14, 0x1
        mov     ecx, 0x3
        mov     rax, [rsp+0xf0]
        mul     rcx
        add     r8, rax
        adc     r9, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0xf8]
        mul     rcx
        sub     rdx, rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x100]
        mul     rcx
        sub     rdx, rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x108]
        mul     rcx
        sub     rdx, rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x110]
        mul     rcx
        sub     rdx, rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x118]
        mul     rcx
        sub     rdx, rbx
        add     r13, rax
        adc     r14, rdx
        movabs  rax, 0xffffffff00000001
        mul     r14
        add     r8, rax
        adc     r9, rdx
        adc     r10, r14
        mov     rax, r14
        sbb     rcx, rcx
        mov     edx, 0xffffffff
        neg     rcx
        mul     rdx
        add     r9, rax
        adc     r10, rdx
        adc     r11, rcx
        adc     r12, 0x0
        adc     r13, 0x0
        sbb     rcx, rcx
        not     rcx
        mov     edx, 0xffffffff
        xor     rax, rax
        and     rdx, rcx
        sub     rax, rdx
        and     rcx, 0x1
        sub     r8, rax
        mov     [rdi+0x30], r8
        sbb     r9, rdx
        mov     [rdi+0x38], r9
        sbb     r10, rcx
        mov     [rdi+0x40], r10
        sbb     r11, 0x0
        mov     [rdi+0x48], r11
        sbb     r12, 0x0
        mov     [rdi+0x50], r12
        sbb     r13, 0x0
        mov     [rdi+0x58], r13
        CFI_INC_RSP(344)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjmixadd)

Lp384_montjscalarmul_alt_p384_montjmixadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(304)
        mov     [rsp+0x120], rsi
        mov     [rsp+0x128], rdx
        mov     rbx, [rsi+0x60]
        mov     rax, [rsi+0x68]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsi+0x78]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsi+0x88]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsi+0x70]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x68]
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsi+0x80]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsi+0x70]
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsi+0x60]
        mul     rax
        mov     [rsp], r8
        mov     r8, rax
        mov     rax, [rsi+0x68]
        mov     [rsp+0x8], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x70]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x78]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x80]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsi+0x88]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x8]
        adc     rdx, [rsp]
        mov     rbp, rax
        mov     rsi, rdx
        mov     [rsp], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rsi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rsi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rsi, r13
        mov     [rsp], r14
        mov     [rsp+0x8], r15
        mov     [rsp+0x10], rcx
        mov     [rsp+0x18], rbx
        mov     [rsp+0x20], rbp
        mov     [rsp+0x28], rsi
        mov     rsi, [rsp+0x120]
        mov     rcx, [rsp+0x128]
        mov     rbx, [rcx+0x30]
        mov     rax, [rsi+0x60]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsi+0x68]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x70]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsi+0x78]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsi+0x80]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsi+0x88]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rcx+0x38]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rcx+0x40]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rcx+0x48]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rcx+0x50]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rcx+0x58]
        mov     rax, [rsi+0x60]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x68]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x70]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x78]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x80]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x88]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x30], r14
        mov     [rsp+0x38], r15
        mov     [rsp+0x40], r8
        mov     [rsp+0x48], r9
        mov     [rsp+0x50], r10
        mov     [rsp+0x58], r11
        mov     rcx, [rsp+0x128]
        mov     rbx, [rcx]
        mov     rax, [rsp]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x10]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x18]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x20]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x28]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rcx+0x8]
        mov     rax, [rsp]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rcx+0x10]
        mov     rax, [rsp]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rcx+0x18]
        mov     rax, [rsp]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rcx+0x20]
        mov     rax, [rsp]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rcx+0x28]
        mov     rax, [rsp]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x60], r14
        mov     [rsp+0x68], r15
        mov     [rsp+0x70], r8
        mov     [rsp+0x78], r9
        mov     [rsp+0x80], r10
        mov     [rsp+0x88], r11
        mov     rbx, [rsp+0x30]
        mov     rax, [rsp]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x10]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x18]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x20]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x28]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0x38]
        mov     rax, [rsp]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0x40]
        mov     rax, [rsp]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0x48]
        mov     rax, [rsp]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0x50]
        mov     rax, [rsp]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0x58]
        mov     rax, [rsp]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x10]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x18]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x20]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x30], r14
        mov     [rsp+0x38], r15
        mov     [rsp+0x40], r8
        mov     [rsp+0x48], r9
        mov     [rsp+0x50], r10
        mov     [rsp+0x58], r11
        mov     rsi, [rsp+0x120]
        mov     rax, [rsp+0x60]
        sub     rax, [rsi]
        mov     rdx, [rsp+0x68]
        sbb     rdx, [rsi+0x8]
        mov     r8, [rsp+0x70]
        sbb     r8, [rsi+0x10]
        mov     r9, [rsp+0x78]
        sbb     r9, [rsi+0x18]
        mov     r10, [rsp+0x80]
        sbb     r10, [rsi+0x20]
        mov     r11, [rsp+0x88]
        sbb     r11, [rsi+0x28]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0xf0], rax
        sbb     rdx, rcx
        mov     [rsp+0xf8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x100], r8
        sbb     r9, 0x0
        mov     [rsp+0x108], r9
        sbb     r10, 0x0
        mov     [rsp+0x110], r10
        sbb     r11, 0x0
        mov     [rsp+0x118], r11
        mov     rsi, [rsp+0x120]
        mov     rax, [rsp+0x30]
        sub     rax, [rsi+0x30]
        mov     rdx, [rsp+0x38]
        sbb     rdx, [rsi+0x38]
        mov     r8, [rsp+0x40]
        sbb     r8, [rsi+0x40]
        mov     r9, [rsp+0x48]
        sbb     r9, [rsi+0x48]
        mov     r10, [rsp+0x50]
        sbb     r10, [rsi+0x50]
        mov     r11, [rsp+0x58]
        sbb     r11, [rsi+0x58]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0x30], rax
        sbb     rdx, rcx
        mov     [rsp+0x38], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x40], r8
        sbb     r9, 0x0
        mov     [rsp+0x48], r9
        sbb     r10, 0x0
        mov     [rsp+0x50], r10
        sbb     r11, 0x0
        mov     [rsp+0x58], r11
        mov     rbx, [rsp+0xf0]
        mov     rax, [rsp+0xf8]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x110]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsp+0x100]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0xf8]
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsp+0x110]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x100]
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x118]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x118]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsp+0xf0]
        mul     rax
        mov     [rsp+0x90], r8
        mov     r8, rax
        mov     rax, [rsp+0xf8]
        mov     [rsp+0x98], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x100]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x108]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x118]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x98]
        adc     rdx, [rsp+0x90]
        mov     rbp, rax
        mov     rsi, rdx
        mov     [rsp+0x90], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp+0x90]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rsi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rsi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rsi, r13
        mov     [rsp+0x90], r14
        mov     [rsp+0x98], r15
        mov     [rsp+0xa0], rcx
        mov     [rsp+0xa8], rbx
        mov     [rsp+0xb0], rbp
        mov     [rsp+0xb8], rsi
        mov     rbx, [rsp+0x30]
        mov     rax, [rsp+0x38]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x48]
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x58]
        mul     rbx
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x50]
        mov     r15, rax
        mov     rcx, rdx
        mov     rbx, [rsp+0x40]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x38]
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        adc     rcx, 0x0
        mov     rbx, [rsp+0x50]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rbx, [rsp+0x40]
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, rbp
        add     r15, rax
        adc     rcx, rdx
        sbb     rbp, rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x58]
        sub     rdx, rbp
        xor     ebp, ebp
        add     rcx, rax
        adc     rbx, rdx
        adc     ebp, ebp
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x58]
        add     rbx, rax
        adc     rbp, rdx
        xor     r8d, r8d
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rcx, rcx
        adc     rbx, rbx
        adc     rbp, rbp
        adc     r8d, r8d
        mov     rax, [rsp+0x30]
        mul     rax
        mov     [rsp], r8
        mov     r8, rax
        mov     rax, [rsp+0x38]
        mov     [rsp+0x8], rbp
        add     r9, rdx
        sbb     rbp, rbp
        mul     rax
        neg     rbp
        adc     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x40]
        mul     rax
        neg     rbp
        adc     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x48]
        mul     rax
        neg     rbp
        adc     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x50]
        mul     rax
        neg     rbp
        adc     rcx, rax
        adc     rbx, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x58]
        mul     rax
        neg     rbp
        adc     rax, [rsp+0x8]
        adc     rdx, [rsp]
        mov     rbp, rax
        mov     rsi, rdx
        mov     [rsp], rbx
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r8, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r9, r8
        sbb     r10, rdx
        sbb     r11, rax
        sbb     r12, 0x0
        sbb     r13, 0x0
        mov     r8, rbx
        sbb     r8, 0x0
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r9, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r10, r9
        sbb     r11, rdx
        sbb     r12, rax
        sbb     r13, 0x0
        sbb     r8, 0x0
        mov     r9, rbx
        sbb     r9, 0x0
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r10, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r11, r10
        sbb     r12, rdx
        sbb     r13, rax
        sbb     r8, 0x0
        sbb     r9, 0x0
        mov     r10, rbx
        sbb     r10, 0x0
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r11, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r12, r11
        sbb     r13, rdx
        sbb     r8, rax
        sbb     r9, 0x0
        sbb     r10, 0x0
        mov     r11, rbx
        sbb     r11, 0x0
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r12, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r13, r12
        sbb     r8, rdx
        sbb     r9, rax
        sbb     r10, 0x0
        sbb     r11, 0x0
        mov     r12, rbx
        sbb     r12, 0x0
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     r13, rax
        mov     eax, 0x0
        adc     rdx, rbx
        adc     eax, eax
        sub     r8, r13
        sbb     r9, rdx
        sbb     r10, rax
        sbb     r11, 0x0
        sbb     r12, 0x0
        mov     r13, rbx
        sbb     r13, 0x0
        mov     rbx, [rsp]
        add     r14, r8
        adc     r15, r9
        adc     rcx, r10
        adc     rbx, r11
        adc     rbp, r12
        adc     rsi, r13
        mov     r8d, 0x0
        adc     r8, r8
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     r9d, 0xffffffff
        adc     r9, r15
        mov     r10d, 0x1
        adc     r10, rcx
        adc     r11, rbx
        adc     r12, rbp
        adc     r13, rsi
        adc     r8, 0x0
        cmovne  r14, rax
        cmovne  r15, r9
        cmovne  rcx, r10
        cmovne  rbx, r11
        cmovne  rbp, r12
        cmovne  rsi, r13
        mov     [rsp], r14
        mov     [rsp+0x8], r15
        mov     [rsp+0x10], rcx
        mov     [rsp+0x18], rbx
        mov     [rsp+0x20], rbp
        mov     [rsp+0x28], rsi
        mov     rsi, [rsp+0x120]
        mov     rbx, [rsi]
        mov     rax, [rsp+0x90]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x98]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0xa0]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0xa8]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0xb0]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0xb8]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsi+0x8]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsi+0x10]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsi+0x18]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsi+0x20]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsi+0x28]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], r8
        mov     [rsp+0xd8], r9
        mov     [rsp+0xe0], r10
        mov     [rsp+0xe8], r11
        mov     rbx, [rsp+0x60]
        mov     rax, [rsp+0x90]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x98]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0xa0]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0xa8]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0xb0]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0xb8]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0x68]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0x70]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0x78]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0x80]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0x88]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x60], r14
        mov     [rsp+0x68], r15
        mov     [rsp+0x70], r8
        mov     [rsp+0x78], r9
        mov     [rsp+0x80], r10
        mov     [rsp+0x88], r11
        mov     rax, [rsp]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0xe8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp], rax
        sbb     rdx, rcx
        mov     [rsp+0x8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        mov     rax, [rsp+0x60]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0x68]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x70]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x78]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x80]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x88]
        sbb     r11, [rsp+0xe8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0x90], rax
        sbb     rdx, rcx
        mov     [rsp+0x98], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0xa0], r8
        sbb     r9, 0x0
        mov     [rsp+0xa8], r9
        sbb     r10, 0x0
        mov     [rsp+0xb0], r10
        sbb     r11, 0x0
        mov     [rsp+0xb8], r11
        mov     rsi, [rsp+0x120]
        mov     rbx, [rsi+0x60]
        mov     rax, [rsp+0xf0]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0xf8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x100]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x108]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x110]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x118]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsi+0x68]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsi+0x70]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsi+0x78]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsi+0x80]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsi+0x88]
        mov     rax, [rsp+0xf0]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xf8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x100]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x108]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x110]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x118]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xf0], r14
        mov     [rsp+0xf8], r15
        mov     [rsp+0x100], r8
        mov     [rsp+0x108], r9
        mov     [rsp+0x110], r10
        mov     [rsp+0x118], r11
        mov     rax, [rsp]
        sub     rax, [rsp+0x60]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x68]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x70]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x78]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x80]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x88]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp], rax
        sbb     rdx, rcx
        mov     [rsp+0x8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        mov     rax, [rsp+0xc0]
        sub     rax, [rsp]
        mov     rdx, [rsp+0xc8]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsp+0xd0]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0xd8]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsp+0xe0]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsp+0xe8]
        sbb     r11, [rsp+0x28]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0xc0], rax
        sbb     rdx, rcx
        mov     [rsp+0xc8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0xd0], r8
        sbb     r9, 0x0
        mov     [rsp+0xd8], r9
        sbb     r10, 0x0
        mov     [rsp+0xe0], r10
        sbb     r11, 0x0
        mov     [rsp+0xe8], r11
        mov     rsi, [rsp+0x120]
        mov     rbx, [rsi+0x30]
        mov     rax, [rsp+0x90]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x98]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0xa0]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0xa8]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0xb0]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0xb8]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsi+0x38]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsi+0x40]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsi+0x48]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsi+0x50]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsi+0x58]
        mov     rax, [rsp+0x90]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x98]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa0]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0x90], r14
        mov     [rsp+0x98], r15
        mov     [rsp+0xa0], r8
        mov     [rsp+0xa8], r9
        mov     [rsp+0xb0], r10
        mov     [rsp+0xb8], r11
        mov     rbx, [rsp+0xc0]
        mov     rax, [rsp+0x30]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x38]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x40]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x48]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x50]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x58]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rsp+0xc8]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rsp+0xd0]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rsp+0xd8]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rsp+0xe0]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rsp+0xe8]
        mov     rax, [rsp+0x30]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x38]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x40]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], r8
        mov     [rsp+0xd8], r9
        mov     [rsp+0xe0], r10
        mov     [rsp+0xe8], r11
        mov     rax, [rsp+0xc0]
        sub     rax, [rsp+0x90]
        mov     rdx, [rsp+0xc8]
        sbb     rdx, [rsp+0x98]
        mov     r8, [rsp+0xd0]
        sbb     r8, [rsp+0xa0]
        mov     r9, [rsp+0xd8]
        sbb     r9, [rsp+0xa8]
        mov     r10, [rsp+0xe0]
        sbb     r10, [rsp+0xb0]
        mov     r11, [rsp+0xe8]
        sbb     r11, [rsp+0xb8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0xc0], rax
        sbb     rdx, rcx
        mov     [rsp+0xc8], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0xd0], r8
        sbb     r9, 0x0
        mov     [rsp+0xd8], r9
        sbb     r10, 0x0
        mov     [rsp+0xe0], r10
        sbb     r11, 0x0
        mov     [rsp+0xe8], r11
        mov     rsi, [rsp+0x120]
        mov     rax, [rsi+0x60]
        mov     rdx, [rsi+0x68]
        or      rax, [rsi+0x70]
        or      rdx, [rsi+0x78]
        or      rax, [rsi+0x80]
        or      rdx, [rsi+0x88]
        or      rax, rdx
        mov     rcx, [rsp+0x128]
        mov     rax, [rcx]
        mov     r8, [rsp]
        cmove   r8, rax
        mov     rax, [rcx+0x8]
        mov     r9, [rsp+0x8]
        cmove   r9, rax
        mov     rax, [rcx+0x10]
        mov     r10, [rsp+0x10]
        cmove   r10, rax
        mov     rax, [rcx+0x18]
        mov     r11, [rsp+0x18]
        cmove   r11, rax
        mov     rax, [rcx+0x20]
        mov     rbx, [rsp+0x20]
        cmove   rbx, rax
        mov     rax, [rcx+0x28]
        mov     rbp, [rsp+0x28]
        cmove   rbp, rax
        mov     rax, [rcx+0x30]
        mov     r12, [rsp+0xc0]
        cmove   r12, rax
        mov     rax, [rcx+0x38]
        mov     r13, [rsp+0xc8]
        cmove   r13, rax
        mov     rax, [rcx+0x40]
        mov     r14, [rsp+0xd0]
        cmove   r14, rax
        mov     rax, [rcx+0x48]
        mov     r15, [rsp+0xd8]
        cmove   r15, rax
        mov     rax, [rcx+0x50]
        mov     rdx, [rsp+0xe0]
        cmove   rdx, rax
        mov     rax, [rcx+0x58]
        mov     rcx, [rsp+0xe8]
        cmove   rcx, rax
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], rbx
        mov     [rdi+0x28], rbp
        mov     [rdi+0x30], r12
        mov     [rdi+0x38], r13
        mov     [rdi+0x40], r14
        mov     [rdi+0x48], r15
        mov     [rdi+0x50], rdx
        mov     [rdi+0x58], rcx
        mov     r8, [rsp+0xf0]
        mov     r9, [rsp+0xf8]
        mov     r10, [rsp+0x100]
        mov     r11, [rsp+0x108]
        mov     rbx, [rsp+0x110]
        mov     rbp, [rsp+0x118]
        movabs  rax, 0xffffffff00000001
        cmove   r8, rax
        mov     eax, 0xffffffff
        cmove   r9, rax
        mov     rax, 0x1
        cmove   r10, rax
        mov     eax, 0x0
        cmove   r11, rax
        cmove   rbx, rax
        cmove   rbp, rax
        mov     [rdi+0x60], r8
        mov     [rdi+0x68], r9
        mov     [rdi+0x70], r10
        mov     [rdi+0x78], r11
        mov     [rdi+0x80], rbx
        mov     [rdi+0x88], rbp
        CFI_INC_RSP(304)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_p384_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montinv_p384)

Lp384_montjscalarmul_alt_bignum_montinv_p384:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(336)
        mov     [rsp+0x140], rdi
        mov     eax, 0xffffffff
        mov     [rsp], rax
        mov     rbx, rax
        not     rbx
        mov     [rsp+0x8], rbx
        xor     ebp, ebp
        lea     rcx, [rbp-0x2]
        mov     [rsp+0x10], rcx
        lea     rdx, [rbp-0x1]
        mov     [rsp+0x18], rdx
        mov     [rsp+0x20], rdx
        mov     [rsp+0x28], rdx
        mov     [rsp+0x30], rbp
        mov     r8, [rsi]
        sub     r8, rax
        mov     r9, [rsi+0x8]
        sbb     r9, rbx
        mov     r10, [rsi+0x10]
        sbb     r10, rcx
        mov     r11, [rsi+0x18]
        sbb     r11, rdx
        mov     r12, [rsi+0x20]
        sbb     r12, rdx
        mov     r13, [rsi+0x28]
        sbb     r13, rdx
        cmovb   r8, [rsi]
        cmovb   r9, [rsi+0x8]
        cmovb   r10, [rsi+0x10]
        cmovb   r11, [rsi+0x18]
        cmovb   r12, [rsi+0x20]
        cmovb   r13, [rsi+0x28]
        mov     [rsp+0x40], r8
        mov     [rsp+0x48], r9
        mov     [rsp+0x50], r10
        mov     [rsp+0x58], r11
        mov     [rsp+0x60], r12
        mov     [rsp+0x68], r13
        mov     [rsp+0x70], rbp
        xor     eax, eax
        mov     [rsp+0x80], rax
        mov     [rsp+0x88], rax
        mov     [rsp+0x90], rax
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rax
        mov     [rsp+0xa8], rax
        mov     [rsp+0xc0], rax
        movabs  rcx, 0xfffff00000000800
        mov     [rsp+0xc8], rcx
        movabs  rdx, 0x1000000007ff
        mov     [rsp+0xd0], rdx
        btr     rcx, 0xb
        mov     [rsp+0xd8], rcx
        mov     [rsp+0xe0], rdx
        bts     rax, 0xb
        mov     [rsp+0xe8], rax
        mov     QWORD PTR [rsp+0x110], 0xf
        mov     QWORD PTR [rsp+0x118], 0x1
        jmp     Lp384_montjscalarmul_alt_inv_midloop
Lp384_montjscalarmul_alt_inv_loop:
        mov     r9, r8
        sar     r9, 0x3f
        xor     r8, r9
        sub     r8, r9
        mov     r11, r10
        sar     r11, 0x3f
        xor     r10, r11
        sub     r10, r11
        mov     r13, r12
        sar     r13, 0x3f
        xor     r12, r13
        sub     r12, r13
        mov     r15, r14
        sar     r15, 0x3f
        xor     r14, r15
        sub     r14, r15
        mov     rax, r8
        and     rax, r9
        mov     rdi, r10
        and     rdi, r11
        add     rdi, rax
        mov     [rsp+0x100], rdi
        mov     rax, r12
        and     rax, r13
        mov     rsi, r14
        and     rsi, r15
        add     rsi, rax
        mov     [rsp+0x108], rsi
        xor     ebx, ebx
        mov     rax, [rsp]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x40]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x40]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0x8]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x48]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp], rdi
        xor     edi, edi
        mov     rax, [rsp+0x8]
        xor     rax, r13
        mul     r12
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x48]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x40], rsi
        xor     esi, esi
        mov     rax, [rsp+0x10]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x50]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x8], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x10]
        xor     rax, r13
        mul     r12
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x50]
        xor     rax, r15
        mul     r14
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x48], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x18]
        xor     rax, r9
        mul     r8
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x58]
        xor     rax, r11
        mul     r10
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x10], rcx
        xor     ecx, ecx
        mov     rax, [rsp+0x18]
        xor     rax, r13
        mul     r12
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x58]
        xor     rax, r15
        mul     r14
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x50], rdi
        xor     edi, edi
        mov     rax, [rsp+0x20]
        xor     rax, r9
        mul     r8
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x60]
        xor     rax, r11
        mul     r10
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x18], rsi
        xor     esi, esi
        mov     rax, [rsp+0x20]
        xor     rax, r13
        mul     r12
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x60]
        xor     rax, r15
        mul     r14
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x58], rbx
        mov     rax, [rsp+0x28]
        xor     rax, r9
        mov     rbx, [rsp+0x30]
        xor     rbx, r9
        and     rbx, r8
        neg     rbx
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r11
        mov     rdx, [rsp+0x70]
        xor     rdx, r11
        and     rdx, r10
        sub     rbx, rdx
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x20], rbp
        shrd    rdi, rbx, 0x3b
        sar     rbx, 0x3b
        mov     rax, [rsp+0x28]
        mov     [rsp+0x28], rdi
        mov     rdi, [rsp+0x30]
        mov     [rsp+0x30], rbx
        xor     rax, r13
        xor     rdi, r13
        and     rdi, r12
        neg     rdi
        mul     r12
        add     rsi, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r15
        mov     rdx, [rsp+0x70]
        xor     rdx, r15
        and     rdx, r14
        sub     rdi, rdx
        mul     r14
        add     rsi, rax
        adc     rdi, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x60], rcx
        shrd    rsi, rdi, 0x3b
        mov     [rsp+0x68], rsi
        sar     rdi, 0x3b
        mov     [rsp+0x70], rdi
        mov     rbx, [rsp+0x100]
        mov     rbp, [rsp+0x108]
        xor     ecx, ecx
        mov     rax, [rsp+0x80]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xc0]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0x80]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x80], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xc0]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xc0], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x88]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xc8]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0x88]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x88], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xc8]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xc8], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0x90]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xd0]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0x90]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x90], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xd0]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xd0], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x98]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0x98]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x98], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xd8], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0xa0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0xa0]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xa0], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xe0], rbp
        mov     rax, [rsp+0xa8]
        xor     rax, r9
        mov     rbx, r9
        and     rbx, r8
        neg     rbx
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     rbx, rdx
        mul     r10
        add     rcx, rax
        adc     rdx, rbx
        mov     rax, [rsp+0xa8]
        mov     [rsp+0xa8], rcx
        mov     [rsp+0xb0], rdx
        xor     rax, r13
        mov     rcx, r13
        and     rcx, r12
        neg     rcx
        mul     r12
        add     rsi, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r15
        mov     rdx, r15
        and     rdx, r14
        sub     rcx, rdx
        mul     r14
        add     rsi, rax
        adc     rdx, rcx
        mov     [rsp+0xe8], rsi
        mov     [rsp+0xf0], rdx
        movabs  r8, 0xe000000000000000
        xor     eax, eax
        add     r8, [rsp+0x80]
        mov     r9, 0x1fffffff
        lea     rax, [rax-0x1]
        adc     r9, [rsp+0x88]
        movabs  r10, 0xdfffffffe0000000
        adc     r10, [rsp+0x90]
        mov     r11, [rsp+0x98]
        adc     r11, rax
        mov     r12, [rsp+0xa0]
        adc     r12, rax
        mov     r13, [rsp+0xa8]
        adc     r13, rax
        movabs  r14, 0x1fffffffffffffff
        adc     r14, [rsp+0xb0]
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rax, rax
        add     r14, rbx
        adc     rax, 0x0
        neg     rax
        movabs  rbx, 0xffffffff
        and     rbx, rax
        movabs  rcx, 0xffffffff00000000
        and     rcx, rax
        mov     rdx, 0xfffffffffffffffe
        and     rdx, rax
        sub     r9, rbx
        mov     [rsp+0x80], r9
        sbb     r10, rcx
        mov     [rsp+0x88], r10
        sbb     r11, rdx
        mov     [rsp+0x90], r11
        sbb     r12, rax
        mov     [rsp+0x98], r12
        sbb     r13, rax
        mov     [rsp+0xa0], r13
        sbb     r14, rax
        mov     [rsp+0xa8], r14
        movabs  r8, 0xe000000000000000
        xor     eax, eax
        add     r8, [rsp+0xc0]
        mov     r9, 0x1fffffff
        lea     rax, [rax-0x1]
        adc     r9, [rsp+0xc8]
        movabs  r10, 0xdfffffffe0000000
        adc     r10, [rsp+0xd0]
        mov     r11, [rsp+0xd8]
        adc     r11, rax
        mov     r12, [rsp+0xe0]
        adc     r12, rax
        mov     r13, [rsp+0xe8]
        adc     r13, rax
        movabs  r14, 0x1fffffffffffffff
        adc     r14, [rsp+0xf0]
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rax, rax
        add     r14, rbx
        adc     rax, 0x0
        neg     rax
        movabs  rbx, 0xffffffff
        and     rbx, rax
        movabs  rcx, 0xffffffff00000000
        and     rcx, rax
        mov     rdx, 0xfffffffffffffffe
        and     rdx, rax
        sub     r9, rbx
        mov     [rsp+0xc0], r9
        sbb     r10, rcx
        mov     [rsp+0xc8], r10
        sbb     r11, rdx
        mov     [rsp+0xd0], r11
        sbb     r12, rax
        mov     [rsp+0xd8], r12
        sbb     r13, rax
        mov     [rsp+0xe0], r13
        sbb     r14, rax
        mov     [rsp+0xe8], r14
Lp384_montjscalarmul_alt_inv_midloop:
        mov     rsi, [rsp+0x118]
        mov     rdx, [rsp]
        mov     rcx, [rsp+0x40]
        mov     rbx, rdx
        and     rbx, 0xfffff
        movabs  rax, 0xfffffe0000000000
        or      rbx, rax
        and     rcx, 0xfffff
        movabs  rax, 0xc000000000000000
        or      rcx, rax
        mov     rax, 0xfffffffffffffffe
        xor     ebp, ebp
        mov     edx, 0x2
        mov     rdi, rbx
        mov     r8, rax
        test    rsi, rsi
        cmovs   r8, rbp
        test    rcx, 0x1
        cmove   r8, rbp
        cmove   rdi, rbp
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        sar     rcx, 1
        mov     eax, 0x100000
        lea     rdx, [rbx+rax]
        lea     rdi, [rcx+rax]
        shl     rdx, 0x16
        shl     rdi, 0x16
        sar     rdx, 0x2b
        sar     rdi, 0x2b
        movabs  rax, 0x20000100000
        lea     rbx, [rbx+rax]
        lea     rcx, [rcx+rax]
        sar     rbx, 0x2a
        sar     rcx, 0x2a
        mov     [rsp+0x120], rdx
        mov     [rsp+0x128], rbx
        mov     [rsp+0x130], rdi
        mov     [rsp+0x138], rcx
        mov     r12, [rsp]
        imul    rdi, r12
        imul    r12, rdx
        mov     r13, [rsp+0x40]
        imul    rbx, r13
        imul    r13, rcx
        add     r12, rbx
        add     r13, rdi
        sar     r12, 0x14
        sar     r13, 0x14
        mov     rbx, r12
        and     rbx, 0xfffff
        movabs  rax, 0xfffffe0000000000
        or      rbx, rax
        mov     rcx, r13
        and     rcx, 0xfffff
        movabs  rax, 0xc000000000000000
        or      rcx, rax
        mov     rax, 0xfffffffffffffffe
        mov     edx, 0x2
        mov     rdi, rbx
        mov     r8, rax
        test    rsi, rsi
        cmovs   r8, rbp
        test    rcx, 0x1
        cmove   r8, rbp
        cmove   rdi, rbp
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        sar     rcx, 1
        mov     eax, 0x100000
        lea     r8, [rbx+rax]
        lea     r10, [rcx+rax]
        shl     r8, 0x16
        shl     r10, 0x16
        sar     r8, 0x2b
        sar     r10, 0x2b
        movabs  rax, 0x20000100000
        lea     r15, [rbx+rax]
        lea     r11, [rcx+rax]
        sar     r15, 0x2a
        sar     r11, 0x2a
        mov     rbx, r13
        mov     rcx, r12
        imul    r12, r8
        imul    rbx, r15
        add     r12, rbx
        imul    r13, r11
        imul    rcx, r10
        add     r13, rcx
        sar     r12, 0x14
        sar     r13, 0x14
        mov     rbx, r12
        and     rbx, 0xfffff
        movabs  rax, 0xfffffe0000000000
        or      rbx, rax
        mov     rcx, r13
        and     rcx, 0xfffff
        movabs  rax, 0xc000000000000000
        or      rcx, rax
        mov     rax, [rsp+0x120]
        imul    rax, r8
        mov     rdx, [rsp+0x130]
        imul    rdx, r15
        imul    r8, [rsp+0x128]
        imul    r15, [rsp+0x138]
        add     r15, r8
        lea     r9, [rax+rdx]
        mov     rax, [rsp+0x120]
        imul    rax, r10
        mov     rdx, [rsp+0x130]
        imul    rdx, r11
        imul    r10, [rsp+0x128]
        imul    r11, [rsp+0x138]
        add     r11, r10
        lea     r13, [rax+rdx]
        mov     rax, 0xfffffffffffffffe
        mov     edx, 0x2
        mov     rdi, rbx
        mov     r8, rax
        test    rsi, rsi
        cmovs   r8, rbp
        test    rcx, 0x1
        cmove   r8, rbp
        cmove   rdi, rbp
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        sar     rcx, 1
        mov     eax, 0x100000
        lea     r8, [rbx+rax]
        lea     r12, [rcx+rax]
        shl     r8, 0x15
        shl     r12, 0x15
        sar     r8, 0x2b
        sar     r12, 0x2b
        movabs  rax, 0x20000100000
        lea     r10, [rbx+rax]
        lea     r14, [rcx+rax]
        sar     r10, 0x2b
        sar     r14, 0x2b
        mov     rax, r9
        imul    rax, r8
        mov     rdx, r13
        imul    rdx, r10
        imul    r8, r15
        imul    r10, r11
        add     r10, r8
        lea     r8, [rax+rdx]
        mov     rax, r9
        imul    rax, r12
        mov     rdx, r13
        imul    rdx, r14
        imul    r12, r15
        imul    r14, r11
        add     r14, r12
        lea     r12, [rax+rdx]
        mov     [rsp+0x118], rsi
        dec     QWORD PTR [rsp+0x110]
        jne     Lp384_montjscalarmul_alt_inv_loop
        mov     rax, [rsp]
        mov     rcx, [rsp+0x40]
        imul    rax, r8
        imul    rcx, r10
        add     rax, rcx
        sar     rax, 0x3f
        mov     r9, r8
        sar     r9, 0x3f
        xor     r8, r9
        sub     r8, r9
        xor     r9, rax
        mov     r11, r10
        sar     r11, 0x3f
        xor     r10, r11
        sub     r10, r11
        xor     r11, rax
        mov     r13, r12
        sar     r13, 0x3f
        xor     r12, r13
        sub     r12, r13
        xor     r13, rax
        mov     r15, r14
        sar     r15, 0x3f
        xor     r14, r15
        sub     r14, r15
        xor     r15, rax
        mov     rax, r8
        and     rax, r9
        mov     r12, r10
        and     r12, r11
        add     r12, rax
        xor     r13d, r13d
        mov     rax, [rsp+0x80]
        xor     rax, r9
        mul     r8
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0xc0]
        xor     rax, r11
        mul     r10
        add     r12, rax
        mov     [rsp+0x80], r12
        adc     r13, rdx
        xor     r14d, r14d
        mov     rax, [rsp+0x88]
        xor     rax, r9
        mul     r8
        add     r13, rax
        adc     r14, rdx
        mov     rax, [rsp+0xc8]
        xor     rax, r11
        mul     r10
        add     r13, rax
        mov     [rsp+0x88], r13
        adc     r14, rdx
        xor     r15d, r15d
        mov     rax, [rsp+0x90]
        xor     rax, r9
        mul     r8
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+0xd0]
        xor     rax, r11
        mul     r10
        add     r14, rax
        mov     [rsp+0x90], r14
        adc     r15, rdx
        xor     r14d, r14d
        mov     rax, [rsp+0x98]
        xor     rax, r9
        mul     r8
        add     r15, rax
        adc     r14, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r11
        mul     r10
        add     r15, rax
        mov     [rsp+0x98], r15
        adc     r14, rdx
        xor     r15d, r15d
        mov     rax, [rsp+0xa0]
        xor     rax, r9
        mul     r8
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r11
        mul     r10
        add     r14, rax
        mov     [rsp+0xa0], r14
        adc     r15, rdx
        mov     rax, [rsp+0xa8]
        xor     rax, r9
        and     r9, r8
        neg     r9
        mul     r8
        add     r15, rax
        adc     r9, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     r9, rdx
        mul     r10
        add     r15, rax
        mov     [rsp+0xa8], r15
        adc     r9, rdx
        mov     [rsp+0xb0], r9
        movabs  r8, 0xe000000000000000
        xor     eax, eax
        add     r8, [rsp+0x80]
        mov     r9, 0x1fffffff
        lea     rax, [rax-0x1]
        adc     r9, [rsp+0x88]
        movabs  r10, 0xdfffffffe0000000
        adc     r10, [rsp+0x90]
        mov     r11, [rsp+0x98]
        adc     r11, rax
        mov     r12, [rsp+0xa0]
        adc     r12, rax
        mov     r13, [rsp+0xa8]
        adc     r13, rax
        movabs  r14, 0x1fffffffffffffff
        adc     r14, [rsp+0xb0]
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rax, rax
        add     r14, rbx
        adc     rax, 0x0
        neg     rax
        movabs  rbx, 0xffffffff
        and     rbx, rax
        movabs  rcx, 0xffffffff00000000
        and     rcx, rax
        mov     rdx, 0xfffffffffffffffe
        and     rdx, rax
        sub     r9, rbx
        mov     [rsp+0x80], r9
        sbb     r10, rcx
        mov     [rsp+0x88], r10
        sbb     r11, rdx
        mov     [rsp+0x90], r11
        sbb     r12, rax
        mov     [rsp+0x98], r12
        sbb     r13, rax
        mov     [rsp+0xa0], r13
        sbb     r14, rax
        mov     [rsp+0xa8], r14
        mov     eax, 0xffffffff
        mov     rbx, rax
        not     rbx
        xor     ebp, ebp
        lea     rcx, [rbp-0x2]
        lea     rdx, [rbp-0x1]
        mov     r8, [rsp+0x80]
        sub     r8, rax
        mov     r9, [rsp+0x88]
        sbb     r9, rbx
        mov     r10, [rsp+0x90]
        sbb     r10, rcx
        mov     r11, [rsp+0x98]
        sbb     r11, rdx
        mov     r12, [rsp+0xa0]
        sbb     r12, rdx
        mov     r13, [rsp+0xa8]
        sbb     r13, rdx
        cmovb   r8, [rsp+0x80]
        cmovb   r9, [rsp+0x88]
        cmovb   r10, [rsp+0x90]
        cmovb   r11, [rsp+0x98]
        cmovb   r12, [rsp+0xa0]
        cmovb   r13, [rsp+0xa8]
        mov     rdi, [rsp+0x140]
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        CFI_INC_RSP(336)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montinv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montmul_p384)

Lp384_montjscalarmul_alt_bignum_montmul_p384:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     rcx, rdx
        mov     rbx, [rcx]
        mov     rax, [rsi]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsi+0x8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x10]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsi+0x18]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsi+0x20]
        mul     rbx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsi+0x28]
        mul     rbx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rbx, r8
        shl     rbx, 0x20
        add     rbx, r8
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r8, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r8
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbp
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     rbx, 0x0
        add     r14, rbx
        adc     r15, 0x0
        mov     rbx, [rcx+0x8]
        mov     rax, [rsi]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r8
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r8
        add     r14, rax
        adc     r15, rdx
        sbb     r8, r8
        neg     r8
        mov     rbx, r9
        shl     rbx, 0x20
        add     rbx, r9
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r9, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r9
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, rbp
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rbx, 0x0
        add     r15, rbx
        adc     r8, 0x0
        mov     rbx, [rcx+0x10]
        mov     rax, [rsi]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r9
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r9
        add     r15, rax
        adc     r8, rdx
        sbb     r9, r9
        neg     r9
        mov     rbx, r10
        shl     rbx, 0x20
        add     rbx, r10
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r10, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r10
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r11, rax
        sbb     r12, rdx
        sbb     r13, rbp
        sbb     r14, 0x0
        sbb     r15, 0x0
        sbb     rbx, 0x0
        add     r8, rbx
        adc     r9, 0x0
        mov     rbx, [rcx+0x18]
        mov     rax, [rsi]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r10
        add     r12, rax
        adc     r13, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r10
        add     r13, rax
        adc     r14, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r10
        add     r14, rax
        adc     r15, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r10
        add     r15, rax
        adc     r8, rdx
        sbb     r10, r10
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r10
        add     r8, rax
        adc     r9, rdx
        sbb     r10, r10
        neg     r10
        mov     rbx, r11
        shl     rbx, 0x20
        add     rbx, r11
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r11, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r11
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r12, rax
        sbb     r13, rdx
        sbb     r14, rbp
        sbb     r15, 0x0
        sbb     r8, 0x0
        sbb     rbx, 0x0
        add     r9, rbx
        adc     r10, 0x0
        mov     rbx, [rcx+0x20]
        mov     rax, [rsi]
        mul     rbx
        add     r12, rax
        adc     r13, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r11
        add     r13, rax
        adc     r14, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r11
        add     r14, rax
        adc     r15, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r11
        add     r15, rax
        adc     r8, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r11
        add     r8, rax
        adc     r9, rdx
        sbb     r11, r11
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r11
        add     r9, rax
        adc     r10, rdx
        sbb     r11, r11
        neg     r11
        mov     rbx, r12
        shl     rbx, 0x20
        add     rbx, r12
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r12, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r12
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r13, rax
        sbb     r14, rdx
        sbb     r15, rbp
        sbb     r8, 0x0
        sbb     r9, 0x0
        sbb     rbx, 0x0
        add     r10, rbx
        adc     r11, 0x0
        mov     rbx, [rcx+0x28]
        mov     rax, [rsi]
        mul     rbx
        add     r13, rax
        adc     r14, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r12
        add     r14, rax
        adc     r15, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r12
        add     r15, rax
        adc     r8, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r12
        add     r8, rax
        adc     r9, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x20]
        mul     rbx
        sub     rdx, r12
        add     r9, rax
        adc     r10, rdx
        sbb     r12, r12
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, r12
        add     r10, rax
        adc     r11, rdx
        sbb     r12, r12
        neg     r12
        mov     rbx, r13
        shl     rbx, 0x20
        add     rbx, r13
        xor     ebp, ebp
        movabs  rax, 0xffffffff00000001
        mul     rbx
        mov     r13, rdx
        movabs  rax, 0xffffffff
        mul     rbx
        add     rax, r13
        adc     rdx, rbx
        adc     ebp, ebp
        sub     r14, rax
        sbb     r15, rdx
        sbb     r8, rbp
        sbb     r9, 0x0
        sbb     r10, 0x0
        sbb     rbx, 0x0
        add     r11, rbx
        adc     r12, 0x0
        xor     edx, edx
        xor     ebp, ebp
        xor     r13d, r13d
        movabs  rax, 0xffffffff00000001
        add     rax, r14
        mov     ebx, 0xffffffff
        adc     rbx, r15
        mov     ecx, 0x1
        adc     rcx, r8
        adc     rdx, r9
        adc     rbp, r10
        adc     r13, r11
        adc     r12, 0x0
        cmovne  r14, rax
        cmovne  r15, rbx
        cmovne  r8, rcx
        cmovne  r9, rdx
        cmovne  r10, rbp
        cmovne  r11, r13
        mov     [rdi], r14
        mov     [rdi+0x8], r15
        mov     [rdi+0x10], r8
        mov     [rdi+0x18], r9
        mov     [rdi+0x20], r10
        mov     [rdi+0x28], r11
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmul_alt_bignum_montmul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
