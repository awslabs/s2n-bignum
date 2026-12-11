// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-384, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[6], point[18], bscalar[6]; output res[18]
//
// extern void p384_jscalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18],
//    const uint64_t bscalar[static 6]);
//
// Input and output points are assumed to be in Jacobian form, as for
// p384_jscalarmul_alt: each point argument is a triple (x,y,z) representing
// the affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. The coordinates are in the usual
// (non-Montgomery) form; the Montgomery-domain analog is
// p384_montjscalarmuldouble_VARIABLE_TIME_alt.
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
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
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

S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt):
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
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_standard)
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_standard:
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
        lea     gtab, [rip+S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt_table)]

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

// Set the first Jacobian table entry to the point, or to G with z = 1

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
        mov     r9, 0x0000000000000001
        cmovz   r8, r9
        mov     [rsp+JTAB+96], r8
        mov     r8, [rdx+104]
        cmovz   r8, rax
        mov     [rsp+JTAB+104], r8
        mov     r8, [rdx+112]
        cmovz   r8, rax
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
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode)

        lea     rdi, [rsp+DIGG]
        lea     rsi, [rsp+SCALARG]
        mov     edx, 7
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_384, none of these additions is exceptional.

        lea     rdi, [rsp+TMP]
        lea     rsi, [rsp+JTAB]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)

        lea     rdi, [rsp+JTAB+JACSIZE*1]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (modular multiplications).

        lea     rdi, [rsp+PRODZ]
        lea     rsi, [rsp+JTAB+2*NUMSIZE]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*1]
        lea     rsi, [rsp+PRODZ]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*2]
        lea     rsi, [rsp+PRODZ+NUMSIZE*1]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*3]
        lea     rsi, [rsp+PRODZ+NUMSIZE*2]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*4]
        lea     rsi, [rsp+PRODZ+NUMSIZE*3]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*5]
        lea     rsi, [rsp+PRODZ+NUMSIZE*4]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+PRODZ+NUMSIZE*6]
        lea     rsi, [rsp+PRODZ+NUMSIZE*5]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Invert the full product

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+PRODZ+NUMSIZE*6]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p384)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*5]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 7

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*7]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*7+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*7+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*4]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 6

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*6+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*6+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 5

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*5+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*5+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 4

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*4+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*4+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*1]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 3

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*3+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*3+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 2

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*2+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*2+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 1

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*1]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+AFFSIZE*1+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*1+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

// Convert entry 0

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ATAB+NUMSIZE]
        lea     rsi, [rsp+JTAB+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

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

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        lea     rdi, [rsp+ACC]
        lea     rsi, [rsp+ACC]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)

        movzx   esi, BYTE PTR [digq+j]
        test    esi, esi
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_alt_skipq
        xor     esi, 0x80
        sub     rsi, 0x80
        lea     rdi, [rsp+ATAB]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzx   esi, BYTE PTR [digg+j]
        test    esi, esi
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_alt_skipg
        xor     esi, 0x80
        sub     rsi, 0x80
        mov     rdi, gtab
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_skipg:

        sub     j, 1
        jnc     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_mainloop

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
S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME_alt)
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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode:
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
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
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
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_recode)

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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk:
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
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        mov     rax, [rsp+TMP_C+96]
        or      rax, [rsp+TMP_C+104]
        or      rax, [rsp+TMP_C+112]
        or      rax, [rsp+TMP_C+120]
        or      rax, [rsp+TMP_C+128]
        or      rax, [rsp+TMP_C+136]
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+ACC_C+96]
        lea     rdx, [rsp+ACC_C+96]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ZZ3_C]
        lea     rsi, [rsp+ZZ2_C]
        lea     rdx, [rsp+ACC_C+96]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+TABENT_C+48]
        lea     rdx, [rsp+ZZ3_C]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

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
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        lea     rdi, [rsp+ACC_C]
        lea     rsi, [rsp+ACC_C]
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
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

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

// Local copies of subroutines, complete clones at the moment

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(400)
        mov     [rsp+0x150], rsi
        mov     [rsp+0x158], rdx
        mov     rsi, [rsp+0x158]
        mov     rax, [rsi+0x60]
        mul     rax
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x68]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsi+0x68]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x70]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x78]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x70]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x80]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsi+0x70]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x88]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x88]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsi+0x78]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x88]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x80]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x88]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp], r15
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rbx
        mov     [rsp+0x18], rcx
        mov     [rsp+0x20], rdx
        mov     [rsp+0x28], rbp
        mov     rsi, [rsp+0x150]
        mov     rcx, [rsp+0x158]
        mov     rax, [rcx+0x60]
        mul     QWORD PTR [rsi+0x30]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rcx+0x60]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rcx+0x68]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rcx+0x60]
        mul     QWORD PTR [rsi+0x40]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rcx+0x68]
        mul     QWORD PTR [rsi+0x38]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rcx+0x70]
        mul     QWORD PTR [rsi+0x30]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rcx+0x60]
        mul     QWORD PTR [rsi+0x48]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rcx+0x68]
        mul     QWORD PTR [rsi+0x40]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rcx+0x70]
        mul     QWORD PTR [rsi+0x38]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rcx+0x78]
        mul     QWORD PTR [rsi+0x30]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rcx+0x60]
        mul     QWORD PTR [rsi+0x50]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rcx+0x68]
        mul     QWORD PTR [rsi+0x48]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rcx+0x70]
        mul     QWORD PTR [rsi+0x40]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rcx+0x78]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rcx+0x80]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rcx+0x60]
        mul     QWORD PTR [rsi+0x58]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rcx+0x68]
        mul     QWORD PTR [rsi+0x50]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rcx+0x70]
        mul     QWORD PTR [rsi+0x48]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rcx+0x78]
        mul     QWORD PTR [rsi+0x40]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rcx+0x80]
        mul     QWORD PTR [rsi+0x38]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rcx+0x88]
        mul     QWORD PTR [rsi+0x30]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rcx+0x68]
        mul     QWORD PTR [rsi+0x58]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rcx+0x70]
        mul     QWORD PTR [rsi+0x50]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rcx+0x78]
        mul     QWORD PTR [rsi+0x48]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rcx+0x80]
        mul     QWORD PTR [rsi+0x40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rcx+0x88]
        mul     QWORD PTR [rsi+0x38]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rcx+0x70]
        mul     QWORD PTR [rsi+0x58]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rcx+0x78]
        mul     QWORD PTR [rsi+0x50]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rcx+0x80]
        mul     QWORD PTR [rsi+0x48]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rcx+0x88]
        mul     QWORD PTR [rsi+0x40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rcx+0x78]
        mul     QWORD PTR [rsi+0x58]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rcx+0x80]
        mul     QWORD PTR [rsi+0x50]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rcx+0x88]
        mul     QWORD PTR [rsi+0x48]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rcx+0x80]
        mul     QWORD PTR [rsi+0x58]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rcx+0x88]
        mul     QWORD PTR [rsi+0x50]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rcx+0x88]
        mul     QWORD PTR [rsi+0x58]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x30], r15
        mov     [rsp+0x38], rax
        mov     [rsp+0x40], rbx
        mov     [rsp+0x48], rcx
        mov     [rsp+0x50], rdx
        mov     [rsp+0x58], rbp
        mov     rsi, [rsp+0x150]
        mov     rcx, [rsp+0x158]
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x30]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x40]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x38]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x30]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x48]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x40]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x38]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x30]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x50]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x48]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x40]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x58]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x50]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x48]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x40]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x38]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x30]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x58]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x50]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x48]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x38]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x58]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x50]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x48]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x58]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x50]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x48]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x58]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x50]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x58]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x60], r15
        mov     [rsp+0x68], rax
        mov     [rsp+0x70], rbx
        mov     [rsp+0x78], rcx
        mov     [rsp+0x80], rdx
        mov     [rsp+0x88], rbp
        mov     rsi, [rsp+0x150]
        mov     rax, [rsi+0x60]
        mul     rax
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x68]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsi+0x68]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x70]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x78]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x70]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x80]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsi+0x70]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x88]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x88]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsi+0x78]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x88]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x80]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x88]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x90], r15
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rbx
        mov     [rsp+0xa8], rcx
        mov     [rsp+0xb0], rdx
        mov     [rsp+0xb8], rbp
        mov     rsi, [rsp+0x150]
        mov     rax, [rsp]
        mul     QWORD PTR [rsi]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x10]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x18]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x10]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x20]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x18]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x10]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x28]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x20]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x18]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x10]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x28]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x20]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x18]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x10]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x28]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x20]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x18]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x10]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x28]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x20]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x18]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x28]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x20]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x28]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0xc0], r15
        mov     [rsp+0xc8], rax
        mov     [rsp+0xd0], rbx
        mov     [rsp+0xd8], rcx
        mov     [rsp+0xe0], rdx
        mov     [rsp+0xe8], rbp
        mov     rcx, [rsp+0x158]
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rcx]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rcx+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rcx]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rcx+0x10]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rcx+0x8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rcx]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rcx+0x18]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rcx+0x10]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rcx+0x8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rcx]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rcx+0x20]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rcx+0x18]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rcx+0x10]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rcx+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rcx]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rcx+0x28]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rcx+0x20]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rcx+0x18]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rcx+0x10]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rcx+0x8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rcx]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rcx+0x28]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rcx+0x20]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rcx+0x18]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rcx+0x10]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rcx+0x8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rcx+0x28]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rcx+0x20]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rcx+0x18]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rcx+0x10]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rcx+0x28]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rcx+0x20]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rcx+0x18]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rcx+0x28]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rcx+0x20]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rcx+0x28]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0xf0], r15
        mov     [rsp+0xf8], rax
        mov     [rsp+0x100], rbx
        mov     [rsp+0x108], rcx
        mov     [rsp+0x110], rdx
        mov     [rsp+0x118], rbp
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x30]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x40]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x38]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x30]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x48]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x40]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x38]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x30]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x50]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x48]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x40]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x58]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x50]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x48]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x40]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x38]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x30]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x58]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x50]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x48]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x38]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x58]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x50]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x48]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x58]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x50]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x48]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x58]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x50]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x58]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x30], r15
        mov     [rsp+0x38], rax
        mov     [rsp+0x40], rbx
        mov     [rsp+0x48], rcx
        mov     [rsp+0x50], rdx
        mov     [rsp+0x58], rbp
        mov     rax, [rsp+0xf0]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0xf8]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x100]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x108]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x110]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x118]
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
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x60]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x70]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x68]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x60]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x78]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x70]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x68]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x60]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x78]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x70]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x88]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x80]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x78]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x70]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x68]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x60]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x88]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x80]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x78]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x70]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x68]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x88]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x80]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x78]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x70]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x88]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x80]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x78]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x88]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x80]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x88]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x60], r15
        mov     [rsp+0x68], rax
        mov     [rsp+0x70], rbx
        mov     [rsp+0x78], rcx
        mov     [rsp+0x80], rdx
        mov     [rsp+0x88], rbp
        mov     rax, [rsp+0x60]
        sub     rax, [rsp+0x30]
        mov     rdx, [rsp+0x68]
        sbb     rdx, [rsp+0x38]
        mov     r8, [rsp+0x70]
        sbb     r8, [rsp+0x40]
        mov     r9, [rsp+0x78]
        sbb     r9, [rsp+0x48]
        mov     r10, [rsp+0x80]
        sbb     r10, [rsp+0x50]
        mov     r11, [rsp+0x88]
        sbb     r11, [rsp+0x58]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0x60], rax
        sbb     rdx, rcx
        mov     [rsp+0x68], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x70], r8
        sbb     r9, 0x0
        mov     [rsp+0x78], r9
        sbb     r10, 0x0
        mov     [rsp+0x80], r10
        sbb     r11, 0x0
        mov     [rsp+0x88], r11
        mov     rax, [rsp]
        mul     rax
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x8]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x8]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x10]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x18]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x10]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x20]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x18]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x28]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x20]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x18]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x28]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x20]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x28]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x20]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x28]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x20]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x28]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x90], r15
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rbx
        mov     [rsp+0xa8], rcx
        mov     [rsp+0xb0], rdx
        mov     [rsp+0xb8], rbp
        mov     rax, [rsp+0x60]
        mul     rax
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x68]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x68]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x70]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x78]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x70]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x80]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsp+0x70]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x88]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x88]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsp+0x78]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x88]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x80]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x88]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x120], r15
        mov     [rsp+0x128], rax
        mov     [rsp+0x130], rbx
        mov     [rsp+0x138], rcx
        mov     [rsp+0x140], rdx
        mov     [rsp+0x148], rbp
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xc0]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xd0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xc8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xc0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xd8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xd0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xc8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xc0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xe0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xd8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xd0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xe8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xe0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xd8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xd0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xc8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xc0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xe8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xe0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xd8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xd0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xc8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xe8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xe0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xd8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xd0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xe8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xe0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xd8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xe8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xe0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xe8]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0xc0], r15
        mov     [rsp+0xc8], rax
        mov     [rsp+0xd0], rbx
        mov     [rsp+0xd8], rcx
        mov     [rsp+0xe0], rdx
        mov     [rsp+0xe8], rbp
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xf0]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xf8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xf0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x100]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xf8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xf0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x108]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x100]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xf8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xf0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x110]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x108]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x100]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xf8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xf0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x118]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x110]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x108]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x100]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xf8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xf0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x118]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x110]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x108]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x100]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xf8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x118]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x110]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x108]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x100]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x118]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x110]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x108]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x118]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x110]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x118]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x90], r15
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rbx
        mov     [rsp+0xa8], rcx
        mov     [rsp+0xb0], rdx
        mov     [rsp+0xb8], rbp
        mov     rax, [rsp+0x120]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0xe8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0x120], rax
        sbb     rdx, rcx
        mov     [rsp+0x128], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        mov     rax, [rsp+0x90]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0x98]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0xa0]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0xa8]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0xb0]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0xb8]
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
        mov     rax, [rsp+0x120]
        sub     rax, [rsp+0x90]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0x98]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0xa0]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0xa8]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0xb0]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0xb8]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0x120], rax
        sbb     rdx, rcx
        mov     [rsp+0x128], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        mov     rsi, [rsp+0x150]
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x60]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x70]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x68]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x60]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x78]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x70]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x68]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x60]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x80]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x78]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x70]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x88]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x80]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x78]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x70]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x68]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x60]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x88]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x80]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x78]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x70]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x68]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x88]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x80]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x78]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x70]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x88]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x80]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x78]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x88]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x80]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x88]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp], r15
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rbx
        mov     [rsp+0x18], rcx
        mov     [rsp+0x20], rdx
        mov     [rsp+0x28], rbp
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x30]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x40]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x38]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x30]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x48]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x40]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x38]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x30]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x50]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x48]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x40]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x58]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x50]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x48]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x40]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x38]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x30]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x58]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x50]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x48]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x38]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x58]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x50]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x48]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x58]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x50]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x48]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x58]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x50]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x58]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0xf0], r15
        mov     [rsp+0xf8], rax
        mov     [rsp+0x100], rbx
        mov     [rsp+0x108], rcx
        mov     [rsp+0x110], rdx
        mov     [rsp+0x118], rbp
        mov     rax, [rsp+0xc0]
        sub     rax, [rsp+0x120]
        mov     rdx, [rsp+0xc8]
        sbb     rdx, [rsp+0x128]
        mov     r8, [rsp+0xd0]
        sbb     r8, [rsp+0x130]
        mov     r9, [rsp+0xd8]
        sbb     r9, [rsp+0x138]
        mov     r10, [rsp+0xe0]
        sbb     r10, [rsp+0x140]
        mov     r11, [rsp+0xe8]
        sbb     r11, [rsp+0x148]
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
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x60]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x70]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x68]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x60]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x78]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x70]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x68]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x60]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x80]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x78]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x70]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x88]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x80]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x78]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x70]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x68]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x60]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x88]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x80]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x78]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x70]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x68]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x88]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x80]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x78]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x70]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x88]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x80]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x78]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x88]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x80]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x88]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp], r15
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rbx
        mov     [rsp+0x18], rcx
        mov     [rsp+0x20], rdx
        mov     [rsp+0x28], rbp
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xc0]
        mov     [rsp+0x160], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x168], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xd0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xc8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xc0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x170], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xd8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xd0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xc8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xc0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x178], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xe0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xd8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xd0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x180], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xe8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xe0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xd8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xd0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xc8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xc0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x188], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xe8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xe0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xd8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xd0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xc8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xe8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xe0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xd8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xd0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xe8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xe0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xd8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xe8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xe0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xe8]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x160]
        adc     rax, [rsp+0x168]
        adc     rbx, [rsp+0x170]
        adc     rcx, [rsp+0x178]
        adc     rdx, [rsp+0x180]
        adc     rbp, [rsp+0x188]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0xc0], r15
        mov     [rsp+0xc8], rax
        mov     [rsp+0xd0], rbx
        mov     [rsp+0xd8], rcx
        mov     [rsp+0xe0], rdx
        mov     [rsp+0xe8], rbp
        mov     rax, [rsp+0xc0]
        sub     rax, [rsp+0xf0]
        mov     rdx, [rsp+0xc8]
        sbb     rdx, [rsp+0xf8]
        mov     r8, [rsp+0xd0]
        sbb     r8, [rsp+0x100]
        mov     r9, [rsp+0xd8]
        sbb     r9, [rsp+0x108]
        mov     r10, [rsp+0xe0]
        sbb     r10, [rsp+0x110]
        mov     r11, [rsp+0xe8]
        sbb     r11, [rsp+0x118]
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
        cmove   r8, [rsp]
        cmove   r9, [rsp+0x8]
        cmove   r10, [rsp+0x10]
        cmove   r11, [rsp+0x18]
        cmove   rbx, [rsp+0x20]
        cmove   rbp, [rsp+0x28]
        mov     [rsp], r8
        mov     [rsp+0x8], r9
        mov     [rsp+0x10], r10
        mov     [rsp+0x18], r11
        mov     [rsp+0x20], rbx
        mov     [rsp+0x28], rbp
        mov     rcx, [rsp+0x158]
        mov     rsi, [rsp+0x150]
        mov     r8, [rsp+0x120]
        cmovb   r8, [rsi]
        cmova   r8, [rcx]
        mov     r9, [rsp+0x128]
        cmovb   r9, [rsi+0x8]
        cmova   r9, [rcx+0x8]
        mov     r10, [rsp+0x130]
        cmovb   r10, [rsi+0x10]
        cmova   r10, [rcx+0x10]
        mov     r11, [rsp+0x138]
        cmovb   r11, [rsi+0x18]
        cmova   r11, [rcx+0x18]
        mov     rbx, [rsp+0x140]
        cmovb   rbx, [rsi+0x20]
        cmova   rbx, [rcx+0x20]
        mov     rbp, [rsp+0x148]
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
        mov     r8, [rsp]
        mov     r9, [rsp+0x8]
        mov     r10, [rsp+0x10]
        mov     r11, [rsp+0x18]
        mov     rbx, [rsp+0x20]
        mov     rbp, [rsp+0x28]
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
        CFI_INC_RSP(400)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(392)
        mov     [rsp+0x150], rdi
        mov     rax, [rsi+0x60]
        mul     rax
        mov     [rsp+0x158], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x68]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x160], rbx
        xor     ebx, ebx
        mov     rax, [rsi+0x68]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x70]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x168], rbp
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x78]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x70]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x170], r14
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x80]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsi+0x70]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x178], rbx
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x88]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x180], rbp
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x88]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsi+0x78]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x88]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x80]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x88]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rdi, r13
        shld    rdi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rdi
        sbb     rdi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x158]
        adc     rax, [rsp+0x160]
        adc     rbx, [rsp+0x168]
        adc     rcx, [rsp+0x170]
        adc     rdx, [rsp+0x178]
        adc     rbp, [rsp+0x180]
        adc     rdi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rdi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rdi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rdi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rdi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rdi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rdi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rdi, rdx
        adc     rdi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rdi
        cmovb   rbp, r14
        mov     [rsp], r15
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rbx
        mov     [rsp+0x18], rcx
        mov     [rsp+0x20], rdx
        mov     [rsp+0x28], rbp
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
        mov     [rsp+0x30], rax
        sbb     rcx, rdx
        mov     [rsp+0x38], rcx
        sbb     r8, rbx
        mov     [rsp+0x40], r8
        sbb     r9, 0x0
        mov     [rsp+0x48], r9
        sbb     r10, 0x0
        mov     [rsp+0x50], r10
        sbb     r11, 0x0
        mov     [rsp+0x58], r11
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
        mov     [rsp+0x60], rax
        adc     rcx, rdx
        mov     [rsp+0x68], rcx
        adc     r8, rbx
        mov     [rsp+0x70], r8
        adc     r9, 0x0
        mov     [rsp+0x78], r9
        adc     r10, 0x0
        mov     [rsp+0x80], r10
        adc     r11, 0x0
        mov     [rsp+0x88], r11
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
        mov     [rsp+0x90], rax
        sbb     rdx, rcx
        mov     [rsp+0x98], rdx
        sbb     rax, rax
        and     rcx, rbx
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0xa0], r8
        sbb     r9, 0x0
        mov     [rsp+0xa8], r9
        sbb     r10, 0x0
        mov     [rsp+0xb0], r10
        sbb     r11, 0x0
        mov     [rsp+0xb8], r11
        mov     rax, [rsi+0x30]
        mul     rax
        mov     [rsp+0x158], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsi+0x38]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x160], rbx
        xor     ebx, ebx
        mov     rax, [rsi+0x38]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsi+0x40]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x168], rbp
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsi+0x48]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsi+0x40]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x170], r14
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsi+0x50]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsi+0x48]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsi+0x40]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x178], rbx
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsi+0x58]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsi+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsi+0x48]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x180], rbp
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsi+0x58]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsi+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsi+0x48]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsi+0x58]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x58]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x50]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x58]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x58]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rdi, r13
        shld    rdi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rdi
        sbb     rdi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x158]
        adc     rax, [rsp+0x160]
        adc     rbx, [rsp+0x168]
        adc     rcx, [rsp+0x170]
        adc     rdx, [rsp+0x178]
        adc     rbp, [rsp+0x180]
        adc     rdi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rdi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rdi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rdi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rdi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rdi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rdi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rdi, rdx
        adc     rdi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rdi
        cmovb   rbp, r14
        mov     [rsp+0xc0], r15
        mov     [rsp+0xc8], rax
        mov     [rsp+0xd0], rbx
        mov     [rsp+0xd8], rcx
        mov     [rsp+0xe0], rdx
        mov     [rsp+0xe8], rbp
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x90]
        mov     [rsp+0x158], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x98]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x90]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x160], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xa0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x98]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x90]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x168], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xa8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xa0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x98]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x90]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x170], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xb0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xa8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xa0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x98]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0x90]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x178], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0xb8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xb0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xa8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xa0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0x98]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0x90]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x180], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0xb8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xb0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xa8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xa0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0x98]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0xb8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xb0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xa8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xa0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0xb8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xb0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xa8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0xb8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xb0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsp+0xb8]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rdi, r13
        shld    rdi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rdi
        sbb     rdi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x158]
        adc     rax, [rsp+0x160]
        adc     rbx, [rsp+0x168]
        adc     rcx, [rsp+0x170]
        adc     rdx, [rsp+0x178]
        adc     rbp, [rsp+0x180]
        adc     rdi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rdi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rdi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rdi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rdi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rdi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rdi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rdi, rdx
        adc     rdi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rdi
        cmovb   rbp, r14
        mov     [rsp+0x60], r15
        mov     [rsp+0x68], rax
        mov     [rsp+0x70], rbx
        mov     [rsp+0x78], rcx
        mov     [rsp+0x80], rdx
        mov     [rsp+0x88], rbp
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0xc0]
        mov     [rsp+0x158], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x160], rbx
        xor     ebx, ebx
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0xd0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0xc8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0xc0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x168], rbp
        xor     ebp, ebp
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0xd8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0xd0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0xc8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0xc0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x170], r14
        xor     r8d, r8d
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0xe0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0xd8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0xd0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x178], rbx
        xor     r9d, r9d
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0xe8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0xe0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0xd8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0xd0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0xc8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0xc0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x180], rbp
        xor     r10d, r10d
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0xe8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0xe0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0xd8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0xd0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0xc8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0xe8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0xe0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0xd8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0xd0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0xe8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0xe0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0xd8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0xe8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0xe0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0xe8]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rdi, r13
        shld    rdi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rdi
        sbb     rdi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x158]
        adc     rax, [rsp+0x160]
        adc     rbx, [rsp+0x168]
        adc     rcx, [rsp+0x170]
        adc     rdx, [rsp+0x178]
        adc     rbp, [rsp+0x180]
        adc     rdi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rdi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rdi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rdi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rdi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rdi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rdi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rdi, rdx
        adc     rdi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rdi
        cmovb   rbp, r14
        mov     [rsp+0x90], r15
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rbx
        mov     [rsp+0xa8], rcx
        mov     [rsp+0xb0], rdx
        mov     [rsp+0xb8], rbp
        mov     rax, [rsp+0x60]
        mul     rax
        mov     [rsp+0x158], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x68]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x160], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x68]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x70]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x168], rbp
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x78]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x70]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x170], r14
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x80]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsp+0x70]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x178], rbx
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x88]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x180], rbp
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x88]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsp+0x78]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x88]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x80]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x88]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rdi, r13
        shld    rdi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rdi
        sbb     rdi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x158]
        adc     rax, [rsp+0x160]
        adc     rbx, [rsp+0x168]
        adc     rcx, [rsp+0x170]
        adc     rdx, [rsp+0x178]
        adc     rbp, [rsp+0x180]
        adc     rdi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rdi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rdi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rdi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rdi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rdi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rdi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rdi, rdx
        adc     rdi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rdi
        cmovb   rbp, r14
        mov     [rsp+0xf0], r15
        mov     [rsp+0xf8], rax
        mov     [rsp+0x100], rbx
        mov     [rsp+0x108], rcx
        mov     [rsp+0x110], rdx
        mov     [rsp+0x118], rbp
        mov     rax, [rsp+0x30]
        mul     rax
        mov     [rsp+0x158], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x38]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x160], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x38]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x40]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x168], rbp
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x48]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x40]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x170], r14
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x50]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x48]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsp+0x40]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x178], rbx
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x58]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x48]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x180], rbp
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x58]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsp+0x48]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x58]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x58]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x50]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x58]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x58]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rdi, r13
        shld    rdi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rdi
        sbb     rdi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x158]
        adc     rax, [rsp+0x160]
        adc     rbx, [rsp+0x168]
        adc     rcx, [rsp+0x170]
        adc     rdx, [rsp+0x178]
        adc     rbp, [rsp+0x180]
        adc     rdi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rdi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rdi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rdi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rdi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rdi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rdi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rdi, rdx
        adc     rdi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rdi
        cmovb   rbp, r14
        mov     [rsp+0x30], r15
        mov     [rsp+0x38], rax
        mov     [rsp+0x40], rbx
        mov     [rsp+0x48], rcx
        mov     [rsp+0x50], rdx
        mov     [rsp+0x58], rbp
        movabs  r9, 0xffffffff
        sub     r9, [rsp+0xf0]
        movabs  r10, 0xffffffff00000000
        sbb     r10, [rsp+0xf8]
        mov     r11, 0xfffffffffffffffe
        sbb     r11, [rsp+0x100]
        mov     r12, 0xffffffffffffffff
        sbb     r12, [rsp+0x108]
        mov     r13, 0xffffffffffffffff
        sbb     r13, [rsp+0x110]
        mov     r14, 0xffffffffffffffff
        sbb     r14, [rsp+0x118]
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
        mov     [rsp+0xf0], r8
        sbb     r9, rdx
        mov     [rsp+0xf8], r9
        sbb     r10, rcx
        mov     [rsp+0x100], r10
        sbb     r11, 0x0
        mov     [rsp+0x108], r11
        sbb     r12, 0x0
        mov     [rsp+0x110], r12
        sbb     r13, 0x0
        mov     [rsp+0x118], r13
        mov     rax, [rsp+0xc0]
        mul     rax
        mov     [rsp+0x158], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xc8]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x160], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0xc8]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xd0]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x168], rbp
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xd8]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xd0]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x170], r14
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xe0]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xd8]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsp+0xd0]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x178], rbx
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xe8]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xe0]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0xd8]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x180], rbp
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xe8]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0xe0]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsp+0xd8]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0xe8]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0xd8]
        mul     QWORD PTR [rsp+0xe0]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0xd8]
        mul     QWORD PTR [rsp+0xe8]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xe0]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0xe0]
        mul     QWORD PTR [rsp+0xe8]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xe8]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rdi, r13
        shld    rdi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rdi
        sbb     rdi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x158]
        adc     rax, [rsp+0x160]
        adc     rbx, [rsp+0x168]
        adc     rcx, [rsp+0x170]
        adc     rdx, [rsp+0x178]
        adc     rbp, [rsp+0x180]
        adc     rdi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rdi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rdi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rdi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rdi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rdi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rdi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rdi, rdx
        adc     rdi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rdi
        cmovb   rbp, r14
        mov     [rsp+0x120], r15
        mov     [rsp+0x128], rax
        mov     [rsp+0x130], rbx
        mov     [rsp+0x138], rcx
        mov     [rsp+0x140], rdx
        mov     [rsp+0x148], rbp
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x60]
        mov     [rsp+0x158], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x160], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x70]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x68]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x60]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x168], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x78]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x70]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x68]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x60]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x170], r14
        xor     r8d, r8d
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x78]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x70]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x178], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0xf0]
        mul     QWORD PTR [rsp+0x88]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x80]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x78]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x70]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x68]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x60]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x180], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0xf8]
        mul     QWORD PTR [rsp+0x88]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x80]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x78]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x70]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x68]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x100]
        mul     QWORD PTR [rsp+0x88]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x80]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x78]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x70]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x108]
        mul     QWORD PTR [rsp+0x88]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x80]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x78]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x110]
        mul     QWORD PTR [rsp+0x88]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x80]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x118]
        mul     QWORD PTR [rsp+0x88]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rdi, r13
        shld    rdi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rdi
        sbb     rdi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x158]
        adc     rax, [rsp+0x160]
        adc     rbx, [rsp+0x168]
        adc     rcx, [rsp+0x170]
        adc     rdx, [rsp+0x178]
        adc     rbp, [rsp+0x180]
        adc     rdi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rdi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rdi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rdi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rdi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rdi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rdi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rdi, rdx
        adc     rdi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rdi
        cmovb   rbp, r14
        mov     [rsp+0x60], r15
        mov     [rsp+0x68], rax
        mov     [rsp+0x70], rbx
        mov     [rsp+0x78], rcx
        mov     [rsp+0x80], rdx
        mov     [rsp+0x88], rbp
        mov     rax, [rsp+0x30]
        sub     rax, [rsp]
        mov     rdx, [rsp+0x38]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsp+0x40]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0x48]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsp+0x50]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsp+0x58]
        sbb     r11, [rsp+0x28]
        sbb     rcx, rcx
        mov     ebx, 0xffffffff
        and     rcx, rbx
        xor     rbx, rbx
        sub     rbx, rcx
        sub     rax, rbx
        mov     [rsp+0x30], rax
        sbb     rdx, rcx
        mov     [rsp+0x38], rdx
        sbb     rax, rax
        and     rcx, rbx
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x40], r8
        sbb     r9, 0x0
        mov     [rsp+0x48], r9
        sbb     r10, 0x0
        mov     [rsp+0x50], r10
        sbb     r11, 0x0
        mov     [rsp+0x58], r11
        mov     rdi, [rsp+0x150]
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
        sub     r8, [rsp+0xf0]
        sbb     r9, [rsp+0xf8]
        sbb     r10, [rsp+0x100]
        sbb     r11, [rsp+0x108]
        sbb     r12, [rsp+0x110]
        sbb     r13, [rsp+0x118]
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
        sub     r8, [rsp+0x120]
        movabs  r9, 0xffffffff00000000
        sbb     r9, [rsp+0x128]
        mov     r10, 0xfffffffffffffffe
        sbb     r10, [rsp+0x130]
        mov     r11, 0xffffffffffffffff
        sbb     r11, [rsp+0x138]
        mov     r12, 0xffffffffffffffff
        sbb     r12, [rsp+0x140]
        mov     r13, 0xffffffffffffffff
        sbb     r13, [rsp+0x148]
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
        mov     rax, [rsp+0x60]
        mul     rcx
        add     r8, rax
        adc     r9, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x68]
        mul     rcx
        sub     rdx, rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x70]
        mul     rcx
        sub     rdx, rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x78]
        mul     rcx
        sub     rdx, rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x80]
        mul     rcx
        sub     rdx, rbx
        add     r12, rax
        adc     r13, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x88]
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
        mov     rax, [rsp+0x30]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0x38]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x40]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x48]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x50]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x58]
        sbb     r11, [rsp+0xe8]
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
        CFI_INC_RSP(392)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jmixadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jmixadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(352)
        mov     [rsp+0x120], rsi
        mov     [rsp+0x128], rdx
        mov     rax, [rsi+0x60]
        mul     rax
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x68]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsi+0x68]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x70]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x78]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x70]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x80]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsi+0x70]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x88]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x78]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x88]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsi+0x78]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x88]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x80]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x88]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp], r15
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rbx
        mov     [rsp+0x18], rcx
        mov     [rsp+0x20], rdx
        mov     [rsp+0x28], rbp
        mov     rsi, [rsp+0x120]
        mov     rcx, [rsp+0x128]
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x30]
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x40]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x38]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x30]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        xor     ebp, ebp
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x48]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x40]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x38]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x30]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        xor     r8d, r8d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x50]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x48]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x40]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        xor     r9d, r9d
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rcx+0x58]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x50]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x48]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x40]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x38]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x30]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        xor     r10d, r10d
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rcx+0x58]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x50]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x48]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x38]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rcx+0x58]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x50]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x48]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rcx+0x58]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x50]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x48]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rcx+0x58]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x50]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x88]
        mul     QWORD PTR [rcx+0x58]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x30], r15
        mov     [rsp+0x38], rax
        mov     [rsp+0x40], rbx
        mov     [rsp+0x48], rcx
        mov     [rsp+0x50], rdx
        mov     [rsp+0x58], rbp
        mov     rcx, [rsp+0x128]
        mov     rax, [rsp]
        mul     QWORD PTR [rcx]
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x10]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        xor     ebp, ebp
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x18]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x10]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        xor     r8d, r8d
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x20]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x18]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x10]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        xor     r9d, r9d
        mov     rax, [rsp]
        mul     QWORD PTR [rcx+0x28]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x20]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x18]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x10]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rcx+0x28]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x20]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x18]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x10]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rcx+0x28]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x20]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x18]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x10]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rcx+0x28]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x20]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x18]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rcx+0x28]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x20]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rcx+0x28]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x60], r15
        mov     [rsp+0x68], rax
        mov     [rsp+0x70], rbx
        mov     [rsp+0x78], rcx
        mov     [rsp+0x80], rdx
        mov     [rsp+0x88], rbp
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
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x30]
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x40]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x38]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x30]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        xor     ebp, ebp
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x48]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x40]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x38]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x30]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        xor     r8d, r8d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x50]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x48]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x40]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        xor     r9d, r9d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x58]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x50]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x48]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x40]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x38]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x30]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x58]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x50]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x48]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x38]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x58]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x50]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x48]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x58]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x50]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x48]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x58]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x50]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x58]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x30], r15
        mov     [rsp+0x38], rax
        mov     [rsp+0x40], rbx
        mov     [rsp+0x48], rcx
        mov     [rsp+0x50], rdx
        mov     [rsp+0x58], rbp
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
        mov     rax, [rsp+0x90]
        mul     rax
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x98]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x98]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xa0]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xa8]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xa0]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xb0]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xa8]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsp+0xa0]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xb8]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xb0]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xa8]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xb8]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xb0]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsp+0xa8]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xb8]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xb0]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xb8]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb0]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xb8]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp], r15
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rbx
        mov     [rsp+0x18], rcx
        mov     [rsp+0x20], rdx
        mov     [rsp+0x28], rbp
        mov     rax, [rsp+0x30]
        mul     rax
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x38]
        add     rax, rax
        adc     rdx, rdx
        adc     r14, 0x0
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x38]
        mul     rax
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x40]
        add     rax, rax
        adc     rdx, rdx
        adc     rbx, 0x0
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x48]
        xor     ebp, ebp
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x40]
        add     rcx, rax
        adc     r15, rdx
        adc     rbp, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     rbp, rbp
        add     r14, rcx
        adc     rbx, r15
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x50]
        xor     r8d, r8d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x48]
        add     rcx, rax
        adc     r15, rdx
        adc     r8, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r8, r8
        add     rbx, rcx
        adc     rbp, r15
        adc     r8, 0x0
        mov     rax, [rsp+0x40]
        mul     rax
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x58]
        xor     r9d, r9d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x48]
        add     rcx, rax
        adc     r15, rdx
        adc     r9, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r9, r9
        add     rbp, rcx
        adc     r8, r15
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x58]
        xor     r10d, r10d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r10, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r10, r10
        add     r8, rcx
        adc     r9, r15
        adc     r10, 0x0
        mov     rax, [rsp+0x48]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x58]
        xor     r11d, r11d
        mov     rcx, rax
        mov     r15, rdx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x50]
        add     rcx, rax
        adc     r15, rdx
        adc     r11, 0x0
        add     rcx, rcx
        adc     r15, r15
        adc     r11, r11
        add     r9, rcx
        adc     r10, r15
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x58]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x50]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x58]
        add     rax, rax
        adc     rdx, rdx
        adc     r13, 0x0
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x58]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0xc0], r15
        mov     [rsp+0xc8], rax
        mov     [rsp+0xd0], rbx
        mov     [rsp+0xd8], rcx
        mov     [rsp+0xe0], rdx
        mov     [rsp+0xe8], rbp
        mov     rsi, [rsp+0x120]
        mov     rax, [rsp]
        mul     QWORD PTR [rsi]
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x10]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        xor     ebp, ebp
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x18]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x10]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        xor     r8d, r8d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x20]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x18]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x10]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        xor     r9d, r9d
        mov     rax, [rsp]
        mul     QWORD PTR [rsi+0x28]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x20]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x18]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x10]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsi+0x28]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x20]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x18]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x10]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsi+0x28]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x20]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x18]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x10]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsi+0x28]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x20]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x18]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsi+0x28]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x20]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsi+0x28]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0xf0], r15
        mov     [rsp+0xf8], rax
        mov     [rsp+0x100], rbx
        mov     [rsp+0x108], rcx
        mov     [rsp+0x110], rdx
        mov     [rsp+0x118], rbp
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x60]
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x70]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x68]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x60]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        xor     ebp, ebp
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x78]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x70]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x68]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x60]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        xor     r8d, r8d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x78]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x70]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        xor     r9d, r9d
        mov     rax, [rsp]
        mul     QWORD PTR [rsp+0x88]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x80]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x78]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x70]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x68]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x60]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x8]
        mul     QWORD PTR [rsp+0x88]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x80]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x78]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x70]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x68]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x10]
        mul     QWORD PTR [rsp+0x88]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x80]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x78]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x70]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x18]
        mul     QWORD PTR [rsp+0x88]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x80]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x78]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x20]
        mul     QWORD PTR [rsp+0x88]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x80]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x28]
        mul     QWORD PTR [rsp+0x88]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp], r15
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rbx
        mov     [rsp+0x18], rcx
        mov     [rsp+0x20], rdx
        mov     [rsp+0x28], rbp
        mov     rax, [rsp+0xc0]
        sub     rax, [rsp+0xf0]
        mov     rdx, [rsp+0xc8]
        sbb     rdx, [rsp+0xf8]
        mov     r8, [rsp+0xd0]
        sbb     r8, [rsp+0x100]
        mov     r9, [rsp+0xd8]
        sbb     r9, [rsp+0x108]
        mov     r10, [rsp+0xe0]
        sbb     r10, [rsp+0x110]
        mov     r11, [rsp+0xe8]
        sbb     r11, [rsp+0x118]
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
        mov     rax, [rsp]
        sub     rax, [rsp+0xf0]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0xf8]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x100]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x108]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x110]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x118]
        sbb     rcx, rcx
        mov     esi, 0xffffffff
        and     rcx, rsi
        xor     rsi, rsi
        sub     rsi, rcx
        sub     rax, rsi
        mov     [rsp+0x60], rax
        sbb     rdx, rcx
        mov     [rsp+0x68], rdx
        sbb     rax, rax
        and     rcx, rsi
        neg     rax
        sbb     r8, rcx
        mov     [rsp+0x70], r8
        sbb     r9, 0x0
        mov     [rsp+0x78], r9
        sbb     r10, 0x0
        mov     [rsp+0x80], r10
        sbb     r11, 0x0
        mov     [rsp+0x88], r11
        mov     rsi, [rsp+0x120]
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsi+0x60]
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsi+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsi+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsi+0x70]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsi+0x68]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsi+0x60]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsi+0x78]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsi+0x70]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsi+0x68]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsi+0x60]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsi+0x80]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsi+0x78]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsi+0x70]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsi+0x68]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsi+0x60]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsi+0x88]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsi+0x80]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsi+0x78]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsi+0x70]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsi+0x68]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsi+0x60]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsi+0x88]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsi+0x80]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsi+0x78]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsi+0x70]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsi+0x68]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsi+0x88]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsi+0x80]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsi+0x78]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsi+0x70]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsi+0x88]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsi+0x80]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsi+0x78]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsi+0x88]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsi+0x80]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsi+0x88]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x90], r15
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rbx
        mov     [rsp+0xa8], rcx
        mov     [rsp+0xb0], rdx
        mov     [rsp+0xb8], rbp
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
        mov     rax, [rsp+0xf0]
        sub     rax, [rsp+0xc0]
        mov     rdx, [rsp+0xf8]
        sbb     rdx, [rsp+0xc8]
        mov     r8, [rsp+0x100]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x108]
        sbb     r9, [rsp+0xd8]
        mov     r10, [rsp+0x110]
        sbb     r10, [rsp+0xe0]
        mov     r11, [rsp+0x118]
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
        mov     rsi, [rsp+0x120]
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsi+0x30]
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsi+0x40]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsi+0x38]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsi+0x30]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsi+0x48]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsi+0x40]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsi+0x38]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsi+0x30]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsi+0x50]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsi+0x48]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsi+0x40]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsi+0x58]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsi+0x50]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsi+0x48]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsi+0x40]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsi+0x38]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsi+0x30]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsi+0x58]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsi+0x50]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsi+0x48]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsi+0x40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsi+0x38]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsi+0x58]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsi+0x50]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsi+0x48]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsi+0x40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsi+0x58]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsi+0x50]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsi+0x48]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsi+0x58]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsi+0x50]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x88]
        mul     QWORD PTR [rsi+0x58]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0x60], r15
        mov     [rsp+0x68], rax
        mov     [rsp+0x70], rbx
        mov     [rsp+0x78], rcx
        mov     [rsp+0x80], rdx
        mov     [rsp+0x88], rbp
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0xf0]
        mov     [rsp+0x130], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0xf8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0xf0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x138], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x100]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0xf8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0xf0]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x140], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x108]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x100]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0xf8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0xf0]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x148], r14
        xor     r8d, r8d
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x110]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x108]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x100]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0xf8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0xf0]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x150], rbx
        xor     r9d, r9d
        mov     rax, [rsp+0x30]
        mul     QWORD PTR [rsp+0x118]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x110]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x108]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x100]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0xf8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0xf0]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x158], rbp
        xor     r10d, r10d
        mov     rax, [rsp+0x38]
        mul     QWORD PTR [rsp+0x118]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x110]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x108]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x100]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0xf8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x118]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x110]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x108]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x100]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x118]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x110]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x108]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x118]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x110]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x118]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp+0x130]
        adc     rax, [rsp+0x138]
        adc     rbx, [rsp+0x140]
        adc     rcx, [rsp+0x148]
        adc     rdx, [rsp+0x150]
        adc     rbp, [rsp+0x158]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rsp+0xf0], r15
        mov     [rsp+0xf8], rax
        mov     [rsp+0x100], rbx
        mov     [rsp+0x108], rcx
        mov     [rsp+0x110], rdx
        mov     [rsp+0x118], rbp
        mov     rax, [rsp+0xf0]
        sub     rax, [rsp+0x60]
        mov     rdx, [rsp+0xf8]
        sbb     rdx, [rsp+0x68]
        mov     r8, [rsp+0x100]
        sbb     r8, [rsp+0x70]
        mov     r9, [rsp+0x108]
        sbb     r9, [rsp+0x78]
        mov     r10, [rsp+0x110]
        sbb     r10, [rsp+0x80]
        mov     r11, [rsp+0x118]
        sbb     r11, [rsp+0x88]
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
        mov     rax, [rsi+0x60]
        mov     rdx, [rsi+0x68]
        or      rax, [rsi+0x70]
        or      rdx, [rsi+0x78]
        or      rax, [rsi+0x80]
        or      rdx, [rsi+0x88]
        or      rax, rdx
        mov     rcx, [rsp+0x128]
        mov     rax, [rcx]
        mov     r8, [rsp+0xc0]
        cmove   r8, rax
        mov     rax, [rcx+0x8]
        mov     r9, [rsp+0xc8]
        cmove   r9, rax
        mov     rax, [rcx+0x10]
        mov     r10, [rsp+0xd0]
        cmove   r10, rax
        mov     rax, [rcx+0x18]
        mov     r11, [rsp+0xd8]
        cmove   r11, rax
        mov     rax, [rcx+0x20]
        mov     rbx, [rsp+0xe0]
        cmove   rbx, rax
        mov     rax, [rcx+0x28]
        mov     rbp, [rsp+0xe8]
        cmove   rbp, rax
        mov     rax, [rcx+0x30]
        mov     r12, [rsp+0xf0]
        cmove   r12, rax
        mov     rax, [rcx+0x38]
        mov     r13, [rsp+0xf8]
        cmove   r13, rax
        mov     rax, [rcx+0x40]
        mov     r14, [rsp+0x100]
        cmove   r14, rax
        mov     rax, [rcx+0x48]
        mov     r15, [rsp+0x108]
        cmove   r15, rax
        mov     rax, [rcx+0x50]
        mov     rdx, [rsp+0x110]
        cmove   rdx, rax
        mov     rax, [rcx+0x58]
        mov     rcx, [rsp+0x118]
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
        mov     r8, [rsp+0x90]
        mov     r9, [rsp+0x98]
        mov     r10, [rsp+0xa0]
        mov     r11, [rsp+0xa8]
        mov     rbx, [rsp+0xb0]
        mov     rbp, [rsp+0xb8]
        mov     eax, 0x1
        cmove   r8, rax
        mov     eax, 0x0
        cmove   r9, rax
        cmove   r10, rax
        cmove   r11, rax
        cmove   rbx, rax
        cmove   rbp, rax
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_p384_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p384:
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
        mov     ecx, 0x800
        mov     [rsp+0xc0], rax
        mov     [rsp+0xc8], rcx
        mov     [rsp+0xd0], rax
        mov     [rsp+0xd8], rax
        mov     [rsp+0xe0], rax
        mov     [rsp+0xe8], rax
        mov     QWORD PTR [rsp+0x110], 0xf
        mov     QWORD PTR [rsp+0x118], 0x1
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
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
Lp384_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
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
        jne     Lp384_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(48)
        mov     rcx, rdx
        mov     rax, [rsi]
        mul     QWORD PTR [rcx]
        mov     [rsp], rax
        mov     rbx, rdx
        xor     ebp, ebp
        xor     r14d, r14d
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, r14
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx]
        add     rbx, rax
        adc     rbp, rdx
        adc     r14, 0x0
        mov     [rsp+0x8], rbx
        xor     ebx, ebx
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x10]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, rbx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x8]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx]
        add     rbp, rax
        adc     r14, rdx
        adc     rbx, 0x0
        mov     [rsp+0x10], rbp
        xor     ebp, ebp
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x18]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, rbp
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x10]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x8]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx]
        add     r14, rax
        adc     rbx, rdx
        adc     rbp, 0x0
        mov     [rsp+0x18], r14
        xor     r8d, r8d
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x20]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, r8
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x18]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x10]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x8]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx]
        add     rbx, rax
        adc     rbp, rdx
        adc     r8, 0x0
        mov     [rsp+0x20], rbx
        xor     r9d, r9d
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x28]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x20]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x18]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x10]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x8]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx]
        add     rbp, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x28], rbp
        xor     r10d, r10d
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x28]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x20]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x18]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x10]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        xor     r11d, r11d
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x28]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x20]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x18]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x10]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12d, r12d
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x28]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x20]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x18]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13d, r13d
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x28]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x20]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x28]
        add     r12, rax
        adc     r13, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rbx, r9
        shld    rbx, r8, 0x20
        mov     rcx, r10
        shld    rcx, r9, 0x20
        mov     rdx, r11
        shld    rdx, r10, 0x20
        mov     rbp, r12
        shld    rbp, r11, 0x20
        mov     rsi, r13
        shld    rsi, r12, 0x20
        mov     r14, r13
        shr     r14, 0x20
        xor     r15d, r15d
        sub     r15, rax
        sbb     rax, rbx
        sbb     rbx, rcx
        sbb     rcx, rdx
        sbb     rdx, rbp
        sbb     rbp, rsi
        sbb     rsi, r14
        sbb     r14, 0x0
        add     r15, [rsp]
        adc     rax, [rsp+0x8]
        adc     rbx, [rsp+0x10]
        adc     rcx, [rsp+0x18]
        adc     rdx, [rsp+0x20]
        adc     rbp, [rsp+0x28]
        adc     rsi, 0x0
        adc     r14, 0x0
        add     r15, r8
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r12
        adc     rbp, r13
        adc     rsi, 0x0
        adc     r14, 0x0
        add     rbx, r8
        adc     rcx, r9
        adc     rdx, r10
        adc     rbp, r11
        adc     rsi, r12
        adc     r14, r13
        mov     r8d, 0x0
        adc     r8, r8
        mov     r9, rsi
        shl     r9, 0x20
        mov     r10, r14
        shld    r10, rsi, 0x20
        mov     r11, r8
        shld    r11, r14, 0x20
        xor     r12d, r12d
        sub     r12, r9
        sbb     r9, r10
        sbb     r10, r11
        sbb     r11, 0x0
        add     r12, rsi
        adc     r9, r14
        adc     r10, r8
        adc     r11, 0x0
        add     r10, rsi
        adc     r11, r14
        adc     r8, 0x0
        add     r15, r12
        adc     rax, r9
        adc     rbx, r10
        adc     rcx, r11
        adc     rdx, r8
        adc     rbp, 0x0
        mov     r13d, 0x0
        adc     r13, r13
        movabs  r9, 0xffffffff00000001
        add     r9, r15
        mov     r10d, 0xffffffff
        adc     r10, rax
        mov     r11d, 0x1
        adc     r11, rbx
        mov     r12, rcx
        adc     r12, 0x0
        mov     rsi, rdx
        adc     rsi, 0x0
        mov     r14, rbp
        adc     r14, 0x0
        adc     r13, 0xffffffffffffffff
        cmovb   r15, r9
        cmovb   rax, r10
        cmovb   rbx, r11
        cmovb   rcx, r12
        cmovb   rdx, rsi
        cmovb   rbp, r14
        mov     [rdi], r15
        mov     [rdi+0x8], rax
        mov     [rdi+0x10], rbx
        mov     [rdi+0x18], rcx
        mov     [rdi+0x20], rdx
        mov     [rdi+0x28], rbp
        CFI_INC_RSP(48)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y, both in plain form (6 little-endian
// words each), 3072 bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt_table), 3072
#elif defined(__APPLE__)
.const_data
#endif

        .balign 16
S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_alt_table):

// 1 * G

        .quad   0x3a545e3872760ab7, 0x5502f25dbf55296c
        .quad   0x59f741e082542a38, 0x6e1d3b628ba79b98
        .quad   0x8eb1c71ef320ad74, 0xaa87ca22be8b0537
        .quad   0x7a431d7c90ea0e5f, 0x0a60b1ce1d7e819d
        .quad   0xe9da3113b5f0b8c0, 0xf8f41dbd289a147c
        .quad   0x5d9e98bf9292dc29, 0x3617de4a96262c6f

// 3 * G

        .quad   0x02d7e5c70500c831, 0xb408bbae5026580d
        .quad   0xbea4f240d3566da6, 0xcb9d3910202dcd06
        .quad   0x64793c7e5fdc7d98, 0x077a41d4606ffa14
        .quad   0xb65f28600a2f1df1, 0xc24abd6be4b5d298
        .quad   0xf7684c0edc111eac, 0x8520b41c85115aa5
        .quad   0x7d0bbe9602a9fc99, 0xc995f7ca0b0c4283

// 5 * G

        .quad   0x0abcdbc3836d84bc, 0x37882f4a1ca297e6
        .quad   0x4f6661cbe56583b0, 0xf208e51dbff98fc5
        .quad   0x573cac5ea025e467, 0x11de24a2c251c777
        .quad   0x184414abe6c1713a, 0x3177686d0ae8fb33
        .quad   0x8c986533b6901aeb, 0x284b447754d5dee8
        .quad   0x0f5837e90a00e7c5, 0x8fa696c77440f92d

// 7 * G

        .quad   0x040f05b48fb6d0e1, 0x8b05526f55b9ebb2
        .quad   0x2d58cc9dfa7b1c50, 0xad6fe997fbea5ffa
        .quad   0xf29f8ebf234edffe, 0x283c1d7365ce4788
        .quad   0x64664cdac512ef8c, 0x30d84ede32a78f9e
        .quad   0xd9c92cd01dbd2256, 0x1a61d867ed799729
        .quad   0xba52efdb8c169047, 0x9475c99061e41b88

// 9 * G

        .quad   0x5c55e4461079118b, 0xc388528bfee2b953
        .quad   0xc6cb1ee285fb6e21, 0x2216f7291e6fd3ba
        .quad   0xf1bf29b8b025b78f, 0x8f0a39a4049bcb3e
        .quad   0x262da4f9ac664af8, 0x9e743efedfd51b68
        .quad   0xb7678854aed9b302, 0x9a9b3d7ca3c400c6
        .quad   0x452c4a5322c3a979, 0x62c77e1438b601d6

// 11 * G

        .quad   0x26356f3b55b4ddd8, 0x4749b66e3afb81d6
        .quad   0x56c9fd14892d3f8c, 0x7fe935ed5837c374
        .quad   0xda1eeec2904816c5, 0x099056e27da7b998
        .quad   0x7d5dba8138c5e0bb, 0x5466d51263aaff35
        .quad   0x43ff93f41b52a325, 0x6fc4eed8dfc363fd
        .quad   0x688505544ac5e039, 0x2e4c0c234e30ab96

// 13 * G

        .quad   0xaaf1ca1e3b5cbce7, 0x9ee5f441abd99f1b
        .quad   0x6267bcd1f0f11c13, 0x9632bff9f01f873f
        .quad   0xafdaf5002ffcc6ab, 0xa567ba97b67aea5b
        .quad   0x6423a12736f429cc, 0x776bcb8272218a7d
        .quad   0x86329be057857d66, 0x5185595046932ec0
        .quad   0x644e4147af164ecc, 0xde1b38b3989f3318

// 15 * G

        .quad   0x4b88701a9606860b, 0xa849557a10b6383b
        .quad   0x5b21f9f7da7c4e9c, 0x22a94156fff01c20
        .quad   0x8cc15c11d8135255, 0xb3d13fc8b32b0105
        .quad   0x985d588d33f7bd62, 0x838d24f8b284af50
        .quad   0x84d1114373dfbfd9, 0xeebac4a11d749af4
        .quad   0x1b049b2536164b1b, 0x152919e7df9162a6

// 17 * G

        .quad   0xcaf3a9add9ffcc03, 0x17012a991af1f486
        .quad   0xdcc614e42e5805f8, 0x692befb0733b41e6
        .quad   0x00a5ebbcb13e1a32, 0x4099952208b48896
        .quad   0xfa650ef5e23b09a0, 0x04da4d2faa9680ec
        .quad   0x9b797d277f2388b3, 0x163ad3f8008ad0cd
        .quad   0x39474594af603598, 0x5ecf947778330598

// 19 * G

        .quad   0x9599e68713f5d41b, 0x59c8651060801c0e
        .quad   0x12390b430467aabf, 0xe07dbecca86cd9b0
        .quad   0x16858a211d750b77, 0x8d481dab912bc8ab
        .quad   0x6995b07e75e52245, 0x11ffba5608004e64
        .quad   0x594b32fd7adc0e8c, 0xb2291b68a1039aa0
        .quad   0x7be99f2a60669050, 0xa1592ff012146085

// 21 * G

        .quad   0x626b4c175eb77422, 0x46a37313df88fd64
        .quad   0xf9936136bf42cdb7, 0x606290985f8283f5
        .quad   0xc7817121057d46e1, 0x27935df4e25c6f47
        .quad   0x9d5606eb10c69f84, 0x2b6f8d9838ef0c13
        .quad   0x585d9c4e6c615b53, 0xa4f2d4aec079c6b7
        .quad   0x9ab1a3798d1e3524, 0x380a1a3b4898d4cd

// 23 * G

        .quad   0x1e555ebc684aac81, 0x84a900a91f7c4ab5
        .quad   0xa68749c30c7f9aa4, 0x22c0102fd4293a78
        .quad   0xe741a4a8000d5eb8, 0x3cb647a5df014c23
        .quad   0x79b65fea0d5a2b14, 0x09be21f6414b9be2
        .quad   0x7afbf0557ead6368, 0x6103c7b0218bc837
        .quad   0x4966f85ebdc18cb4, 0x28300479a8f88dd0

// 25 * G

        .quad   0x46f41be83716be9a, 0x31a8a58b3dcb2ca4
        .quad   0x555746bd28fda974, 0x07c4d76fab5ce0a3
        .quad   0x9ee9eb5267946762, 0xe4c6d5cb9183a670
        .quad   0xffaf54d7e6aac897, 0x09a957bbac49722c
        .quad   0x6280b8afe5d6a5a2, 0x5942e18d15922f20
        .quad   0xc0027f165dd74ca9, 0xa37245523aa57845

// 27 * G

        .quad   0x6b4eedfa23e2e546, 0x20761bc15898e1b0
        .quad   0x4acb49c0d7ba04e2, 0x08e3acaa2b4a8d3a
        .quad   0x3c316d5a82c8b705, 0x9c5fa2c13f418e62
        .quad   0x529fb56479f48752, 0x0ef2c4b2213f519b
        .quad   0x6f015651bd9218e3, 0x94fdf1b7da9e5955
        .quad   0x5afe81503cb7bf61, 0xf641de0cb075851a

// 29 * G

        .quad   0x977bb83b1eb1a373, 0xad69e407f57b1e27
        .quad   0xfa46d04f4d4dfca2, 0x6e0af4f41cbcde50
        .quad   0xd7b75810ce554ee5, 0xf1bc35f9656c6eea
        .quad   0x53e0d05ef28faf29, 0x3ffe8f5147848a0e
        .quad   0x531f70960a30e838, 0x8d7aec776d94fc70
        .quad   0xf733c547c0f2b3dc, 0x2458497a559bcdcc

// 31 * G

        .quad   0x0c8361dba9eb28b9, 0x061fa485bd1b8a65
        .quad   0x9d3993124d374e62, 0xc73e3336394c98c5
        .quad   0x04fcfa12c087d446, 0xf2e6f06f0ea533e8
        .quad   0x3152f5ba7852680c, 0x3e8802c6d2fc9ebf
        .quad   0x3fb0b9ac114251cd, 0x4a041a8651780d31
        .quad   0xf9e442612fcffbd1, 0x8f86e464c200bc46

// 33 * G

        .quad   0xaefd7fec482c802a, 0x631eaed97add3fe2
        .quad   0xaf246b3f70bec90d, 0x55492715879f54bd
        .quad   0xa92758f2773bb6c9, 0x38dbd58238c21bbc
        .quad   0x599a066726d333bb, 0xd3145ea7abbf4370
        .quad   0x7b86f2aba9bd9527, 0xeff54a716511f5f1
        .quad   0x12a77e148373d30f, 0x828c26694df81889

// 35 * G

        .quad   0x29e4ae10ae1410ea, 0xc998b7fd7b3813ca
        .quad   0x55a0270e5859145d, 0xc3675bf4f728f3ac
        .quad   0x9b9863d46535a5ab, 0x77c12dceca498ff9
        .quad   0x35747e089cbeef77, 0xc20c5f0bbef22673
        .quad   0x00487a48cee2b22c, 0x396e7fb8964f4304
        .quad   0xd302f0d0bd10269e, 0xeee351bc34276d3a

// 37 * G

        .quad   0x2a07272d05de389d, 0xe56ba2d9cafcb448
        .quad   0x41c36c0122a10654, 0xd850ac1e45c8fcb9
        .quad   0xfdb4300af2deaadc, 0x1221b1e1be96dfe8
        .quad   0x533ffb21939dd273, 0x5f4f2a9231bf6723
        .quad   0xb233124188d17ebb, 0x059953dd8965d97d
        .quad   0x1ad8460e2e216618, 0x50b225fa8a5ed838

// 39 * G

        .quad   0x15ac797ea8f8fedb, 0x4983e9bc8a47b24d
        .quad   0x35b72c15f264347c, 0x31c65d0bd2d3642c
        .quad   0x8224c2dcc11702de, 0x9bc6b65436262167
        .quad   0xc0979304abbcfcd4, 0x6ad799aed585d888
        .quad   0x22e5893043a248bf, 0xdba18218185770c7
        .quad   0x7147eed091efb368, 0x4482f093849864ec

// 41 * G

        .quad   0x10f3f39e87c76293, 0x077b05ca6a94f76d
        .quad   0x10d10234b609b8c7, 0x5185d456b279a184
        .quad   0x411a5ed920a88b09, 0x2ce37b2917ad0d5c
        .quad   0xcf8a7d7be2a7607e, 0x4dda48b4fa5d1dfd
        .quad   0x8208f6db859227bb, 0xbab5b7b88f803547
        .quad   0xdabde6f484adc04f, 0xbf27e3e07ba0ebb9

// 43 * G

        .quad   0x80dddc249a26a33d, 0xaa49a4148fbebc67
        .quad   0xaba8ddfa4745a605, 0x4de52ef9689a5eb5
        .quad   0xa5a2ff485cf5a64f, 0x9c3adb9111fe252c
        .quad   0x344000dc47355061, 0xdbae5b8175af7420
        .quad   0x4c69c4c0108a6a32, 0x69dcb8452f057663
        .quad   0x50b9f80b22b4829a, 0x83e8d95f813af4db

// 45 * G

        .quad   0xa5b68a56bbfef50f, 0xb03d491de84ea016
        .quad   0x258449c2e28cd17c, 0xadd9c644fd8393e3
        .quad   0x3bce43bec4f4609e, 0x6ce3bf11431d1d9c
        .quad   0x36dde9917c570471, 0x8105da32421e5cfe
        .quad   0x58d74fe2bc8777e0, 0x918800e37b4e4aa8
        .quad   0x7c76075539542abd, 0xc3325e274b23604e

// 47 * G

        .quad   0xd5254db0689a30fe, 0x21e9e8ccc22e6b2c
        .quad   0xe2a9530742a384f1, 0xc870bf64c76762c0
        .quad   0xa06f4ca5fa30e0bc, 0x1273f595eaba5df1
        .quad   0xcbdaf9963d58f4ce, 0xa7147a032edfc8b0
        .quad   0x13cce2421581486c, 0xa1afe32ae0ca83c2
        .quad   0xa0db552ca682b49f, 0x62737fc8fe0818cb

// 49 * G

        .quad   0x9da43e8e5a0e8cf2, 0x8828f5b191d03d1c
        .quad   0xdd74d976a4911734, 0x7486cc53003ed182
        .quad   0xf504f32fc1211afd, 0xa6c36459d1243ff7
        .quad   0x2e6ddb768c63b40a, 0x38a1bc0bc57b89f6
        .quad   0x22899f57821ad25b, 0x0bd72553fa3365b4
        .quad   0x1cebd105c28a71d0, 0x58279fcdf96c71d9

// 51 * G

        .quad   0xffe06fbae0068fb0, 0xa618a8cc08d1b992
        .quad   0x7126ed3b510b0341, 0x0b4a2a1247e8f2cc
        .quad   0xa86d2c9e23c2f5bc, 0x8bc6057da46fdafb
        .quad   0x6cb597b8e22c2ce9, 0x54c6d084dd6077f5
        .quad   0x42fed20299ce9705, 0x777fe7595994ae0d
        .quad   0xfbf2a22fd1f1985d, 0xfea19f27f6881a60

// 53 * G

        .quad   0x90903c9d776e9fa3, 0xff2ca2a90bdc08ac
        .quad   0x8f41cbe07c3e20b6, 0x88e935bdd5f169ba
        .quad   0x92288353932cf408, 0xa0e5cd10144167c5
        .quad   0xfc5c555ade9e587e, 0x0c9dcbea9d4197aa
        .quad   0xe7dbf0ae17f7fd0a, 0xd6396c943a16024e
        .quad   0xaa542f5c1e7ce4be, 0x120de79718d154fe

// 55 * G

        .quad   0x3bb25771ff2b4f85, 0x30d0a0e2e2ee7c87
        .quad   0xf22f519eeae1eb01, 0xf36d925a4f0112f5
        .quad   0x307d064e7750ab08, 0xa059cd75571b3507
        .quad   0xaec87aa569c8d6cc, 0xa880c76b8849bcd5
        .quad   0x0fa0147d878235aa, 0xfc311351556408ff
        .quad   0x026d8cebfcdfc32e, 0x40f6ae62c5a75f70

// 57 * G

        .quad   0x709d6a38b6ecb8bd, 0x07fd3823a2b10416
        .quad   0x78baa65996532279, 0x6c3eb8b272461fc7
        .quad   0x4f1cec9879cabece, 0x8654ddc7eb10d5a8
        .quad   0xb867bea8e3578549, 0x88d6dbd5abb99b51
        .quad   0x7d1d13d1aa1c7e40, 0x742599e648fd7ea4
        .quad   0x830567af763ec9d0, 0x3127066c11092e88

// 59 * G

        .quad   0xba77d70f99fe20b0, 0xbbf7b15b29f59772
        .quad   0xa2b93e41e5a75d8a, 0x91e7691569202b98
        .quad   0x4296f482176d1b01, 0xcc42cb6ad9f7161a
        .quad   0xda74d5345e24d63f, 0x182916746338781d
        .quad   0xc23168cdfb54deb9, 0xea4223f449e3895e
        .quad   0x91646e65069fa685, 0xbbd6bb6bad8516d3

// 61 * G

        .quad   0x5c24cc10bda2cc75, 0xb5e5a6d1fb4071db
        .quad   0xa92542dbf5872edc, 0x5f729644b4fa011f
        .quad   0x870b7900c1c47689, 0x0a12151e620a81a2
        .quad   0xa13e157ec5a3e83c, 0x84fb986767fb8c48
        .quad   0xcf6593451a9a0698, 0x4479d4c75bb1d9f1
        .quad   0xe15002475bc0a80c, 0x857c802960eaebb7

// 63 * G

        .quad   0xafd574f7e008f8af, 0x941560583def5431
        .quad   0x3c968cfbb83c8f7b, 0xac334769de358b33
        .quad   0x2cae508f5164ca6c, 0xb32e89eb942aab11
        .quad   0xc81abe0944e11e2c, 0x35daedff59e74a1a
        .quad   0x79cddd7a04990095, 0xa770fc48b73edc06
        .quad   0x24e2bf69603ffd5b, 0xb1e3ae7166d97103
