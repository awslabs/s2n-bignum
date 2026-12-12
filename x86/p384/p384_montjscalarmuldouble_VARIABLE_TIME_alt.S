// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-384, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[6], point[18], bscalar[6]; output res[18]
//
// extern void p384_montjscalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18],
//    const uint64_t bscalar[static 6]);
//
// Input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain, as for p384_montjscalarmul_alt.
// Thus, if priming indicates Montgomery form, x' = (2^384 * x) mod p_384
// etc., each point argument is a triple (x',y',z') representing the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-384, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 384-bit numbers
// (they are not reduced modulo n_384). If the result is the point at
// infinity, the output is guaranteed to represent it, i.e. to have its z
// coordinate zero.
//
// This function is NOT constant-time: its run time and its memory access
// pattern depend on all the inputs. It is intended for public data only,
// as in ECDSA signature verification.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point, RCX = bscalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point, R9 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"


        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)
        .text
        .balign 32

// Size of individual field elements and points

#define NUMSIZE 48
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in callee-saved registers across the local subroutine calls

#define gtab rbx
#define j rbp
#define res r12
#define digq r13
#define digg r14

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition). Inside addchk the
// stack pointer is 8 lower because of the pushed return address, so those
// five also have "_C" versions with the offsets adjusted.

#define ACC 0
#define TMP 144
#define TABENT 288
#define ZZ2 384
#define ZZ3 432

#define ACC_C (8+0)
#define TMP_C (8+144)
#define TABENT_C (8+288)
#define ZZ2_C (8+384)
#define ZZ3_C (8+432)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define JTAB 480
#define ATAB 1632
#define PRODZ 2400
#define INVP 2736
#define INVZ 2784
#define INVZ2 2832
#define INVZ3 2880

// Copies of the scalars, zero-extended to 7 words, and their wNAF digits
// (one signed byte per digit, 385 digits each)

#define SCALARQ 2928
#define SCALARG 2992
#define DIGQ 3056
#define DIGG 3456

#define NSPACE 3856

S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt):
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
        mov     rcx, r9
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_standard:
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

// Preserve the "res" input argument and point at the table of G multiples

        mov     res, rdi
        lea     gtab, [rip+S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table)]

// Copy bscalar to "scalarg", zero-extended to 7 words, and zero the top
// word of "scalarq"

        mov     rax, [rcx]
        mov     [rsp+SCALARG], rax
        mov     rax, [rcx+8]
        mov     [rsp+SCALARG+8], rax
        mov     rax, [rcx+16]
        mov     [rsp+SCALARG+16], rax
        mov     rax, [rcx+24]
        mov     [rsp+SCALARG+24], rax
        mov     rax, [rcx+32]
        mov     [rsp+SCALARG+32], rax
        mov     rax, [rcx+40]
        mov     [rsp+SCALARG+40], rax
        xor     eax, eax
        mov     [rsp+SCALARG+48], rax
        mov     [rsp+SCALARQ+48], rax

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_384.
// In the following, ZF is set iff the point is at infinity, and then rax
// is zero.

        mov     rax, [rdx+96]
        or      rax, [rdx+104]
        or      rax, [rdx+112]
        or      rax, [rdx+120]
        or      rax, [rdx+128]
        or      rax, [rdx+136]

// Copy the scalar, or 0, to the low 6 words of "scalarq"

        mov     r8, [rsi]
        cmovz   r8, rax
        mov     [rsp+SCALARQ], r8
        mov     r8, [rsi+8]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+8], r8
        mov     r8, [rsi+16]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+16], r8
        mov     r8, [rsi+24]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+24], r8
        mov     r8, [rsi+32]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+32], r8
        mov     r8, [rsi+40]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+40], r8

// Set the first Jacobian table entry to the point, or to G with z = 1 in
// Montgomery form (2^384 mod p_384)

        mov     r8, [rdx]
        cmovz   r8, [gtab]
        mov     [rsp+JTAB], r8
        mov     r8, [rdx+8]
        cmovz   r8, [gtab+8]
        mov     [rsp+JTAB+8], r8
        mov     r8, [rdx+16]
        cmovz   r8, [gtab+16]
        mov     [rsp+JTAB+16], r8
        mov     r8, [rdx+24]
        cmovz   r8, [gtab+24]
        mov     [rsp+JTAB+24], r8
        mov     r8, [rdx+32]
        cmovz   r8, [gtab+32]
        mov     [rsp+JTAB+32], r8
        mov     r8, [rdx+40]
        cmovz   r8, [gtab+40]
        mov     [rsp+JTAB+40], r8
        mov     r8, [rdx+48]
        cmovz   r8, [gtab+48]
        mov     [rsp+JTAB+48], r8
        mov     r8, [rdx+56]
        cmovz   r8, [gtab+56]
        mov     [rsp+JTAB+56], r8
        mov     r8, [rdx+64]
        cmovz   r8, [gtab+64]
        mov     [rsp+JTAB+64], r8
        mov     r8, [rdx+72]
        cmovz   r8, [gtab+72]
        mov     [rsp+JTAB+72], r8
        mov     r8, [rdx+80]
        cmovz   r8, [gtab+80]
        mov     [rsp+JTAB+80], r8
        mov     r8, [rdx+88]
        cmovz   r8, [gtab+88]
        mov     [rsp+JTAB+88], r8
        mov     r8, [rdx+96]
        mov     r9, 0xffffffff00000001
        cmovz   r8, r9
        mov     [rsp+JTAB+96], r8
        mov     r8, [rdx+104]
        mov     r9, 0x00000000ffffffff
        cmovz   r8, r9
        mov     [rsp+JTAB+104], r8
        mov     r8, [rdx+112]
        mov     r9, 0x0000000000000001
        cmovz   r8, r9
        mov     [rsp+JTAB+112], r8
        mov     r8, [rdx+120]
        cmovz   r8, rax
        mov     [rsp+JTAB+120], r8
        mov     r8, [rdx+128]
        cmovz   r8, rax
        mov     [rsp+JTAB+128], r8
        mov     r8, [rdx+136]
        cmovz   r8, rax
        mov     [rsp+JTAB+136], r8

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        lea     rdi, [rsp+DIGQ]
        lea     rsi, [rsp+SCALARQ]
        mov     edx, 5
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

        lea     rdi, [rsp+DIGG]
        lea     rsi, [rsp+SCALARG]
        mov     edx, 7
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_384, none of these additions is exceptional.

        lea     rdi, [rsp+TMP]
        lea     rsi, [rsp+JTAB]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)

        lea     rdi, [rsp+JTAB+JACSIZE*1]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        lea     rdi, [rsp+PRODZ]
        lea     rsi, [rsp+JTAB+2*NUMSIZE]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*1]
        lea     rsi, [rsp+PRODZ]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*2]
        lea     rsi, [rsp+PRODZ+NUMSIZE*1]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*3]
        lea     rsi, [rsp+PRODZ+NUMSIZE*2]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*4]
        lea     rsi, [rsp+PRODZ+NUMSIZE*3]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*5]
        lea     rsi, [rsp+PRODZ+NUMSIZE*4]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*6]
        lea     rsi, [rsp+PRODZ+NUMSIZE*5]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Invert the full product

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+PRODZ+NUMSIZE*6]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p384)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*5]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 7

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*7]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*7+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*7+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*4]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 6

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*6+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*6+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 5

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*5+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*5+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 4

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*4+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*4+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*1]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 3

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*3+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*3+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 2

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*2+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*2+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 1

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*1]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*1+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*1+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Convert entry 0

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ATAB+NUMSIZE]
        lea     rsi, [rsp+JTAB+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

// Initialize the accumulator to the point at infinity (all zeros)

        xor     eax, eax
        mov     [rsp+ACC], rax
        mov     [rsp+ACC+8], rax
        mov     [rsp+ACC+16], rax
        mov     [rsp+ACC+24], rax
        mov     [rsp+ACC+32], rax
        mov     [rsp+ACC+40], rax
        mov     [rsp+ACC+48], rax
        mov     [rsp+ACC+56], rax
        mov     [rsp+ACC+64], rax
        mov     [rsp+ACC+72], rax
        mov     [rsp+ACC+80], rax
        mov     [rsp+ACC+88], rax
        mov     [rsp+ACC+96], rax
        mov     [rsp+ACC+104], rax
        mov     [rsp+ACC+112], rax
        mov     [rsp+ACC+120], rax
        mov     [rsp+ACC+128], rax
        mov     [rsp+ACC+136], rax

// Main loop over the digit positions from the top, j = 384, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        lea     digq, [rsp+DIGQ]
        lea     digg, [rsp+DIGG]
        mov     ebp, 384

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        lea     rdi, [rsp+ACC]
        lea     rsi, [rsp+ACC]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)

        movzx   esi, BYTE PTR [digq+j]
        test    esi, esi
        jz      Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_skipq
        xor     esi, 0x80
        sub     rsi, 0x80
        lea     rdi, [rsp+ATAB]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzx   esi, BYTE PTR [digg+j]
        test    esi, esi
        jz      Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_skipg
        xor     esi, 0x80
        sub     rsi, 0x80
        mov     rdi, gtab
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_skipg:

        sub     j, 1
        jnc     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop

// Copy the result to the output

        mov     rax, [rsp+ACC]
        mov     [res], rax
        mov     rax, [rsp+ACC+8]
        mov     [res+8], rax
        mov     rax, [rsp+ACC+16]
        mov     [res+16], rax
        mov     rax, [rsp+ACC+24]
        mov     [res+24], rax
        mov     rax, [rsp+ACC+32]
        mov     [res+32], rax
        mov     rax, [rsp+ACC+40]
        mov     [res+40], rax
        mov     rax, [rsp+ACC+48]
        mov     [res+48], rax
        mov     rax, [rsp+ACC+56]
        mov     [res+56], rax
        mov     rax, [rsp+ACC+64]
        mov     [res+64], rax
        mov     rax, [rsp+ACC+72]
        mov     [res+72], rax
        mov     rax, [rsp+ACC+80]
        mov     [res+80], rax
        mov     rax, [rsp+ACC+88]
        mov     [res+88], rax
        mov     rax, [rsp+ACC+96]
        mov     [res+96], rax
        mov     rax, [rsp+ACC+104]
        mov     [res+104], rax
        mov     rax, [rsp+ACC+112]
        mov     [res+112], rax
        mov     rax, [rsp+ACC+120]
        mov     [res+120], rax
        mov     rax, [rsp+ACC+128]
        mov     [res+128], rax
        mov     rax, [rsp+ACC+136]
        mov     [res+136], rax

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
S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_montjscalarmuldouble_VARIABLE_TIME_alt)
#endif

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^384. RDI points at the
// output, 385 signed bytes d_0, ..., d_384; RSI at k as 7 words, the top one
// zero; RDX is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// Registers: r8 = w, r9 = 0, r10 = 2^(w-1), r11 = i, rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode:
        CFI_START
        mov     r8, rdx
        mov     ecx, edx
        mov     r9d, 1
        shl     r9, cl
        dec     ecx
        mov     r10d, 1
        shl     r10, cl
        dec     r9
        mov     rax, [rsi]
        and     rax, r9
        xor     r9d, r9d
        xor     r11d, r11d
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
        mov     rcx, rax
        and     rcx, r10
        lea     rdx, [rcx+rcx]
        neg     rdx
        add     rdx, rax
        shr     rax, 1
        cmovc   rax, rcx
        cmovnc  rdx, r9
        mov     [rdi+r11], dl
        lea     rcx, [r11+r8]
        mov     rdx, rcx
        shr     rdx, 6
        mov     rdx, [rsi+8*rdx]
        shr     rdx, cl
        and     edx, 1
        neg     rdx
        and     rdx, r10
        add     rax, rdx
        inc     r11
        cmp     r11, 385
        jnz     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// RDI points at an affine table whose entry i (at RDI + 96 * i) is (2 * i + 1)
// times some point, RSI is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// Only rax, rcx, rdx, rsi, rdi and r8-r10 are modified here; the local
// subroutines called preserve rbx, rbp and r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START

// Point at the table entry, RDI + 96 * (|d| >> 1)

        mov     rax, rsi
        neg     rax
        cmovs   rax, rsi
        shr     rax, 1
        lea     rax, [rax+2*rax]
        shl     rax, 5
        add     rdi, rax

// Copy it to "tabent", with y replaced by p_384 - y if d < 0

        mov     rax, [rdi]
        mov     [rsp+TABENT_C], rax
        mov     rax, [rdi+8]
        mov     [rsp+TABENT_C+8], rax
        mov     rax, [rdi+16]
        mov     [rsp+TABENT_C+16], rax
        mov     rax, [rdi+24]
        mov     [rsp+TABENT_C+24], rax
        mov     rax, [rdi+32]
        mov     [rsp+TABENT_C+32], rax
        mov     rax, [rdi+40]
        mov     [rsp+TABENT_C+40], rax
        mov     rax, 0x00000000ffffffff
        sub     rax, [rdi+48]
        mov     rcx, 0xffffffff00000000
        sbb     rcx, [rdi+56]
        mov     rdx, 0xfffffffffffffffe
        sbb     rdx, [rdi+64]
        mov     r8, 0xffffffffffffffff
        sbb     r8, [rdi+72]
        mov     r9, 0xffffffffffffffff
        sbb     r9, [rdi+80]
        mov     r10, 0xffffffffffffffff
        sbb     r10, [rdi+88]
        test    rsi, rsi
        cmovns  rax, [rdi+48]
        cmovns  rcx, [rdi+56]
        cmovns  rdx, [rdi+64]
        cmovns  r8, [rdi+72]
        cmovns  r9, [rdi+80]
        cmovns  r10, [rdi+88]
        mov     [rsp+TABENT_C+48], rax
        mov     [rsp+TABENT_C+56], rcx
        mov     [rsp+TABENT_C+64], rdx
        mov     [rsp+TABENT_C+72], r8
        mov     [rsp+TABENT_C+80], r9
        mov     [rsp+TABENT_C+88], r10

// Mixed addition tmp := acc + tabent

        lea     rdi, [rsp+TMP_C]
        lea     rsi, [rsp+ACC_C]
        lea     rdx, [rsp+TABENT_C]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        mov     rax, [rsp+TMP_C+96]
        or      rax, [rsp+TMP_C+104]
        or      rax, [rsp+TMP_C+112]
        or      rax, [rsp+TMP_C+120]
        or      rax, [rsp+TMP_C+128]
        or      rax, [rsp+TMP_C+136]
        jnz     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+ACC_C+96]
        lea     rdx, [rsp+ACC_C+96]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ZZ3_C]
        lea     rsi, [rsp+ZZ2_C]
        lea     rdx, [rsp+ACC_C+96]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+TABENT_C+48]
        lea     rdx, [rsp+ZZ3_C]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

        mov     rax, [rsp+ZZ2_C]
        xor     rax, [rsp+ACC_C+48]
        mov     rcx, [rsp+ZZ2_C+8]
        xor     rcx, [rsp+ACC_C+56]
        mov     rdx, [rsp+ZZ2_C+16]
        xor     rdx, [rsp+ACC_C+64]
        mov     r8, [rsp+ZZ2_C+24]
        xor     r8, [rsp+ACC_C+72]
        mov     r9, [rsp+ZZ2_C+32]
        xor     r9, [rsp+ACC_C+80]
        mov     r10, [rsp+ZZ2_C+40]
        xor     r10, [rsp+ACC_C+88]
        or      rax, rcx
        or      rdx, r8
        or      r9, r10
        or      rax, rdx
        or      rax, r9
        jnz     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        lea     rdi, [rsp+ACC_C]
        lea     rsi, [rsp+ACC_C]
        CFI_CALL(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)
        jmp     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
        mov     rax, [rsp+TMP_C]
        mov     [rsp+ACC_C], rax
        mov     rax, [rsp+TMP_C+8]
        mov     [rsp+ACC_C+8], rax
        mov     rax, [rsp+TMP_C+16]
        mov     [rsp+ACC_C+16], rax
        mov     rax, [rsp+TMP_C+24]
        mov     [rsp+ACC_C+24], rax
        mov     rax, [rsp+TMP_C+32]
        mov     [rsp+ACC_C+32], rax
        mov     rax, [rsp+TMP_C+40]
        mov     [rsp+ACC_C+40], rax
        mov     rax, [rsp+TMP_C+48]
        mov     [rsp+ACC_C+48], rax
        mov     rax, [rsp+TMP_C+56]
        mov     [rsp+ACC_C+56], rax
        mov     rax, [rsp+TMP_C+64]
        mov     [rsp+ACC_C+64], rax
        mov     rax, [rsp+TMP_C+72]
        mov     [rsp+ACC_C+72], rax
        mov     rax, [rsp+TMP_C+80]
        mov     [rsp+ACC_C+80], rax
        mov     rax, [rsp+TMP_C+88]
        mov     [rsp+ACC_C+88], rax
        mov     rax, [rsp+TMP_C+96]
        mov     [rsp+ACC_C+96], rax
        mov     rax, [rsp+TMP_C+104]
        mov     [rsp+ACC_C+104], rax
        mov     rax, [rsp+TMP_C+112]
        mov     [rsp+ACC_C+112], rax
        mov     rax, [rsp+TMP_C+120]
        mov     [rsp+ACC_C+120], rax
        mov     rax, [rsp+TMP_C+128]
        mov     [rsp+ACC_C+128], rax
        mov     rax, [rsp+TMP_C+136]
        mov     [rsp+ACC_C+136], rax

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

// Local copies of subroutines, complete clones at the moment

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd:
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble:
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjmixadd)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjmixadd:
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_p384_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p384:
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
        jmp     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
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
Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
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
        jne     Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384:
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

S2N_BN_SIZE_DIRECTIVE(Lp384_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y, both in Montgomery form (6 little-endian
// words each), 3072 bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table), 3072
#elif defined(__APPLE__)
.const_data
#endif

        .balign 16
S2N_BN_SYMBOL(p384_montjscalarmuldouble_VARIABLE_TIME_alt_table):

// 1 * G

        .quad   0x3dd0756649c0b528, 0x20e378e2a0d6ce38
        .quad   0x879c3afc541b4d6e, 0x6454868459a30eff
        .quad   0x812ff723614ede2b, 0x4d3aadc2299e1513
        .quad   0x23043dad4b03a4fe, 0xa1bfa8bf7bb4a9ac
        .quad   0x8bade7562e83b050, 0xc6c3521968f4ffd9
        .quad   0xdd8002263969a840, 0x2b78abc25a15c5e9

// 3 * G

        .quad   0x05e4dbe6c1dc4073, 0xc54ea9fff04f779c
        .quad   0x6b2034e9a170ccf0, 0x3a48d732d51c6c3e
        .quad   0xe36f7e2d263aa470, 0xd283fe68e7c1c3ac
        .quad   0x7e284821c04ee157, 0x92d789a77ae0e36d
        .quad   0x132663c04ef67446, 0x68012d5ad2e1d0b4
        .quad   0xf6db68b15102b339, 0x465465fc983292af

// 5 * G

        .quad   0xbb595eba68f1f0df, 0xc185c0cbcc873466
        .quad   0x7f1eb1b5293c703b, 0x60db2cf5aacc05e6
        .quad   0xc676b987e2e8e4c6, 0xe1bb26b11d178ffb
        .quad   0x2b694ba07073fa21, 0x22c16e2e72f34566
        .quad   0x80b61b3101c35b99, 0x4b237faf982c0411
        .quad   0xe6c5944024de236d, 0x4db1c9d6e209e4a3

// 7 * G

        .quad   0xdf13b9d17d69222b, 0x4ce6415f874774b1
        .quad   0x731edcf8211faa95, 0x5f4215d1659753ed
        .quad   0xf893db589db2df55, 0x932c9f811c89025b
        .quad   0x0996b2207706a61e, 0x135349d5a8641c79
        .quad   0x65aad76f50130844, 0x0ff37c0401fff780
        .quad   0xf57f238e693b0706, 0xd90a16b6af6c9b3e

// 9 * G

        .quad   0x2f5d200e2353b92f, 0xe35d87293fd7e4f9
        .quad   0x26094833a96d745d, 0xdc351dc13cbfff3f
        .quad   0x26d464c6dad54d6a, 0x5cab1d1d53636c6a
        .quad   0xf2813072b18ec0b0, 0x3777e270d742aa2f
        .quad   0x27f061c7033ca7c2, 0xa6ecaccc68ead0d8
        .quad   0x7d9429f4ee69a754, 0xe770633431e8f5c6

// 11 * G

        .quad   0xc7708b19b68b8c7d, 0x4532077c44377aba
        .quad   0x0dcc67706cdad64f, 0x01b8bf56147b6602
        .quad   0xf8d89885f0561d79, 0x9c19e9fc7ba9c437
        .quad   0x764eb146bdc4ba25, 0x604fe46bac144b83
        .quad   0x3ce813298a77e780, 0x2e070f36fe9e682e
        .quad   0x41821d0c3a53287a, 0x9aa62f9f3533f918

// 13 * G

        .quad   0x9b7aeb7e75ccbdfb, 0xb25e28c5f6749a95
        .quad   0x8a7a8e4633b7d4ae, 0xdb5203a8d9c1bd56
        .quad   0xd2657265ed22df97, 0xb51c56e18cf23c94
        .quad   0xf4d394596c3d812d, 0xd8e88f1a87cae0c2
        .quad   0x789a2a48cf4d0fe3, 0xb7feac2dfec38d60
        .quad   0x81fdbd1c3b490ec3, 0x4617adb7cc6979e1

// 15 * G

        .quad   0x446ad8884709f4a9, 0x2b7210e2ec3dabd8
        .quad   0x83ccf19550e07b34, 0x59500917789b3075
        .quad   0x0fc01fd4eb085993, 0xfb62d26f4903026b
        .quad   0x2309cc9d6fe989bb, 0x61609cbd144bd586
        .quad   0x4b23d3a0de06610c, 0xdddc2866d898f470
        .quad   0x8733fc41400c5797, 0x5a68c6fed0bc2716

// 17 * G

        .quad   0x8903e1304b4a3cd0, 0x3ea4ea4c8ff1f43e
        .quad   0xe6fc3f2af655a10d, 0x7be3737d524ffefc
        .quad   0x9f6928555330455e, 0x524f166ee475ce70
        .quad   0x3fcc69cd6c12f055, 0x4e23b6ffd5b9c0da
        .quad   0x49ce6993336bf183, 0xf87d6d854a54504a
        .quad   0x25eb5df1b3c2677a, 0xac37986f55b164c9

// 19 * G

        .quad   0x82a2ed4abaa84c08, 0x22c4cc5f41a8c912
        .quad   0xca109c3b154aad5e, 0x23891298fc38538e
        .quad   0xb3b6639c539802ae, 0xfa0f1f450390d706
        .quad   0x46b78e5db0dc21d0, 0xa8c72d3cc3da2eac
        .quad   0x9170b3786ff2f643, 0x3f5a799bb67f30c3
        .quad   0x15d1dc778264b672, 0xa1d47b23e9577764

// 21 * G

        .quad   0x08265e510422ce2f, 0x88e0d496dd2f9e21
        .quad   0x30128aa06177f75d, 0x2e59ab62bd9ebe69
        .quad   0x1b1a0f6c5df0e537, 0xab16c626dac012b5
        .quad   0x8014214b008c5de7, 0xaa740a9e38f17bea
        .quad   0x262ebb498a149098, 0xb454111e8527cd59
        .quad   0x266ad15aacea5817, 0x21824f411353ccba

// 23 * G

        .quad   0xd1b4e74d12e3683b, 0x990ed20b569b8ef6
        .quad   0xb9d3dd25429c0a18, 0x1c75b8ab2a351783
        .quad   0x61e4ca2b905432f0, 0x80826a69eea8f224
        .quad   0x7fc33a6bec52abad, 0x0bcca3f0a65e4813
        .quad   0x7ad8a132a527cebe, 0xf0138950eaf22c7e
        .quad   0x282d2437566718c1, 0x9dfccb0de2212559

// 25 * G

        .quad   0x1e93722758ce3b83, 0xbb280dfa3cb3fb36
        .quad   0x57d0f3d2e2be174a, 0x9bd51b99208abe1e
        .quad   0x3809ab50de248024, 0xc29c6e2ca5bb7331
        .quad   0x9944fd2e61124f05, 0x83ccbc4e9009e391
        .quad   0x01628f059424a3cc, 0xd6a2f51dea8e4344
        .quad   0xda3e1a3d4cebc96e, 0x1fe6fb42e97809dc

// 27 * G

        .quad   0xa04482d2467d66e4, 0xcf1912934d78291d
        .quad   0x8e0d4168482396f9, 0x7228e2d5d18f14d0
        .quad   0x2f7e8d509c6a58fe, 0xe8ca780e373e5aec
        .quad   0x42aad1d61b68e9f8, 0x58a6d7f569e2f8f4
        .quad   0xd779adfe31da1bea, 0x7d26540638c85a85
        .quad   0x67e67195d44d3cdf, 0x17820a0bc5134ed7

// 29 * G

        .quad   0x019d6ac5d3021470, 0x25846b66780443d6
        .quad   0xce3c15ed55c97647, 0x3dc22d490e3feb0f
        .quad   0x2065b7cba7df26e4, 0xc8b00ae8187cea1f
        .quad   0x1a5284a0865dded3, 0x293c164920c83de2
        .quad   0xab178d26cce851b3, 0x8e6db10b404505fb
        .quad   0xf6f57e7190c82033, 0x1d2a1c015977f16c

// 31 * G

        .quad   0xa39c89317c8906a4, 0xb6e7ecdd9e821ee6
        .quad   0x2ecf8340f0df4fe6, 0xd42f7dc953c14965
        .quad   0x1afb51a3e3ba8285, 0x6c07c4040a3305d1
        .quad   0xdab83288127fc1da, 0xbc0a699b374c4b08
        .quad   0x402a9bab42eb20dd, 0xd7dd464f045a7a1c
        .quad   0x5b3d0d6d36beecc4, 0x475a3e756398a19d

// 33 * G

        .quad   0x61333a382fb3ba63, 0xdf330d9d5b943c86
        .quad   0xbbc7c7ee955ef3af, 0xda631fc160f09efb
        .quad   0x68af622641d5c400, 0xcc9e97a46c833e9d
        .quad   0x7fd73e8e3a625e76, 0x13bf6124c209e55e
        .quad   0x08467cea48b90b91, 0x8a416eb9bb6f0aba
        .quad   0x6fcc93a1b8c31072, 0xa7fd2b619057dad7

// 35 * G

        .quad   0x58a5b5433720ec9b, 0xbb3800d52d7c2fb4
        .quad   0x4a508620dde6bd0a, 0x65f16273a02583fd
        .quad   0x832bd8e34fc78523, 0xd6149f75e9417bc6
        .quad   0xfeb026e93deeb52a, 0x0ce18088a55e0956
        .quad   0x50018998988092a2, 0x22f19fab28f35eee
        .quad   0xac8a877f52ccd35c, 0xb13a8ad830e23f26

// 37 * G

        .quad   0x0202d57de44f61a3, 0x4027704bb5630ef2
        .quad   0xa129e2dff5b54a5d, 0xacb60a7597482b86
        .quad   0x9261ede87ef27114, 0x1eba28f3defc58b5
        .quad   0x6c91c0c98be5589e, 0x2f1643d514594bee
        .quad   0x2ea912435d2ca034, 0xb50649a894047d1f
        .quad   0x284fcbb5638ca337, 0xfa0e07b7fe85bf85

// 39 * G

        .quad   0x7d894f80506e0e42, 0xd984244a8e3d2c46
        .quad   0x6d7edf642b7f006f, 0x36a1cd6dde9b6230
        .quad   0xc9985040b76c0665, 0x587df4d6b89b1fc2
        .quad   0x4c0638476a71ae7a, 0x7b2b0ab3e8294747
        .quad   0x345c553ab53153b8, 0xb646e453436d9fe2
        .quad   0x1a95355f1cd60340, 0x2d7bc128074968fb

// 41 * G

        .quad   0xad148e87bca6d14c, 0x41dfd24d456a201e
        .quad   0x73a82933a80d68f3, 0x89746c8d852ca035
        .quad   0xe3bc778895fd71ae, 0x8764cd2cda92245d
        .quad   0xa2fe2c4782eb23e2, 0x5ac762e00f3c9d6e
        .quad   0x57860ce121646f31, 0xbdc9d6c34f9f589a
        .quad   0x679952c7d193272e, 0x82ea702eeb18f1c5

// 43 * G

        .quad   0x37fa935500846d44, 0x09112fc50578bc8c
        .quad   0xdad9f5b239c4943d, 0x7314f5f0416dbd86
        .quad   0x5cf095a901fefb56, 0x35178bad22dab393
        .quad   0xcf79fc1b36baf1a7, 0x1b7ee42d749e5498
        .quad   0xbce78aa9ede314bb, 0xaaf8e0f6bd0628df
        .quad   0xa974b09415cbf948, 0x8f3f1f63c9632b78

// 45 * G

        .quad   0xd4c411564fddda5b, 0xd4af65c673ad9112
        .quad   0xffe8e0bb39eb8f59, 0xb0040c0e8d6fcf13
        .quad   0x99e1c0c61f2bb599, 0x9c94c858b2ac3405
        .quad   0x8f8878d76eeed85d, 0x62b2f54351fcca3f
        .quad   0xeb3b44a9e5b56918, 0x16f96676b7234e93
        .quad   0x17477722bd2af19e, 0x42eb2979db83a485

// 47 * G

        .quad   0x6f888f7df0c668ca, 0x65c788785f0dc66c
        .quad   0xbfb185125f5b07a0, 0x780abff7d878acd0
        .quad   0x504f21b1570cf950, 0xea5b37c5da233371
        .quad   0x487ae8bd22437ed1, 0x9c701758249cf9b7
        .quad   0xf86562a898fb34ff, 0xdfeea1a265e0fc91
        .quad   0xeef006912e20fc23, 0xac9dfec7dfa72a8b

// 49 * G

        .quad   0xfa5c3aef697136c6, 0x8ea5af63a5ea6fb8
        .quad   0xa669156542e365a4, 0x47c56c115b6e3386
        .quad   0x1197832bcea03f56, 0x0b470bb250e4ea9e
        .quad   0x3113c74313b25712, 0x8d6c174ed2497d48
        .quad   0xfc4486ee49c9ebe8, 0x2487edd57f82bdd3
        .quad   0x771e64415b57be2f, 0x2d1cc518e28b2bdb

// 51 * G

        .quad   0x2c4ccac72070ac8d, 0x1947c0caec4a22b8
        .quad   0xa5e0fb598c5a78d9, 0x464ae8d241a84de7
        .quad   0x3dba16e9daaabc27, 0x16634a504f35cb3c
        .quad   0xadc18bf9b16ec84f, 0x324d067e7359dd35
        .quad   0xdaeac0c3570543f0, 0x0b2240003c887d36
        .quad   0xc69489e2373f1a0d, 0x518b047dcbaa0d97

// 53 * G

        .quad   0x3b1bddc6fbde49ef, 0xdaed7c268a0915cc
        .quad   0x0b0110610f0422a2, 0xcf485c74a7c54b16
        .quad   0x642ec4e615c3aae2, 0xa8ba8f10e0f383ea
        .quad   0x2a2054b495618501, 0xebec6442089efa8b
        .quad   0x5786a19a4e2fa83e, 0xd2c71ad139069963
        .quad   0xadc93d9a481765e2, 0xedf2e3eb7ecc9485

// 55 * G

        .quad   0xbcab5f60069f3367, 0xfd6622bc1718ec3c
        .quad   0xa4fb7867e3a142d6, 0x6078d8bf085faeb3
        .quad   0xfa5cbfda60f4554f, 0xb3fcd5d1690cd408
        .quad   0x4ebdee7d281f7884, 0x82af23aa180a63a7
        .quad   0x8de3107c3d079f61, 0x17c6b5cbbe2334f8
        .quad   0x6a91e73997d0fa06, 0x7460257314ceeed4

// 57 * G

        .quad   0xb14ba61cf97f865c, 0x73bae4c1694b8b0d
        .quad   0xa14967dfac4bbf62, 0x1e9dd1509bf446e0
        .quad   0xc052f3eb1c99ceef, 0x814d7fa07a78c189
        .quad   0xa101a483ab74b05d, 0x7788c258a1737b65
        .quad   0x0d60bab7e809a13c, 0x8f427bc473c81d5b
        .quad   0xd2e130552952c1fc, 0x0a823b9a4b26df63

// 59 * G

        .quad   0xaf467ce227bf64c9, 0xdfca6897f929974c
        .quad   0x64473b595c322738, 0x96a917cf1ed0e315
        .quad   0x3703435b0de64db9, 0x9ba039679267b646
        .quad   0xdf0c2aae3a522fbe, 0x41bdb741b335eff0
        .quad   0xaccf2edd7b059703, 0x6fb34b3028463cce
        .quad   0x96d9ba0bd9e3ca19, 0xff336f12504655c1

// 61 * G

        .quad   0x48da1fd3fc60a6e0, 0x54fb5a34222241e8
        .quad   0x6035e34f772ae080, 0x5ff77ff2332982d0
        .quad   0x2366467300fe51fd, 0xc93ea049ef6ba006
        .quad   0x6640f1177d381266, 0x394d32cd6ae9f4ac
        .quad   0xe6a7885370d303eb, 0x0dda19ffe5275767
        .quad   0xb0a6c77201466d23, 0xc4cc11451fc69829

// 63 * G

        .quad   0xc5c0e6d7aaed89c0, 0x6ce8ead6149a1896
        .quad   0x7a50f7458c949f8f, 0xcd7e35f76e2b71aa
        .quad   0xf6159e519a049f7a, 0x1c9bf0b0f1e52d1e
        .quad   0x3bb6c1f518202c80, 0x8d3a5f621ecd7b1a
        .quad   0x3bb034e888d17f19, 0xdc89bd4997d4048d
        .quad   0xf5af7b8e3735df22, 0x52bb3712a0a689e8
