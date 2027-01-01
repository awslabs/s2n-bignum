// Copyright (c) 2024 The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Precompute the mulcache data for a polynomial in the NTT domain
// Inputs a[256], z[128] and t[128] (signed 16-bit words); output x[128] (signed 16-bit words)
//
// The input array a is assumed to represent 128 linear polynomials
// in the NTT domain, p_i = a[2i] + a[2i+1] * X where each p_i is in
// Fq[X]/(X^2-zeta^i'), with zeta^i' being a power of zeta = 17, with i
// bit-reversed as used for NTTs. For each such polynomial, the mulcache
// value is a[2i+1] * zeta^i' (modulo 3329 as usual), a value useful to
// perform base multiplication of polynomials efficiently. The two other
// table arguments z = zetas and t = twisted zetas are expected to point
// to tables of zeta-related constants whose definitions can be found in
// the mlkem-native repo (mlkem/src/native/aarch64/src/aarch64_zetas.c) or
// our "tests/test.c", as "mulcache_zetas" and "mulcache_zetas_twisted"
//
// extern void mlkem_mulcache_compute
//      (int16_t x[static 128],const int16_t a[static 256],
//       const int16_t z[static 128],const int16_t t[static 128]);
//
// Standard ARM ABI: X0 = x, X1 = a, X2 = z, X3 = t
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_mulcache_compute)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_mulcache_compute)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_mulcache_compute)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_mulcache_compute):
        CFI_START

// This matches the code in the mlkem-native repository at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/proofs/hol_light/aarch64/mlkem/mlkem_poly_mulcache_compute_aarch64_asm.S

        mov w5, #0xd01              // =3329
        dup v6.8h, w5
        mov w5, #0x4ebf             // =20159
        dup v7.8h, w5
        mov x4, #0x10               // =16
        ldr q0, [x1], #0x20
        ldur q2, [x1, #-0x10]
        ldr q19, [x1], #0x20
        ldr q29, [x3], #0x10
        ldur q16, [x1, #-0x10]
        ldr q18, [x2], #0x10
        ldr q26, [x1], #0x20
        ldr q25, [x2], #0x10
        uzp2 v5.8h, v0.8h, v2.8h
        ldr q28, [x3], #0x10
        ldur q7, [x1, #-0x10]
        ldr q2, [x1], #0x20
        uzp2 v27.8h, v19.8h, v16.8h
        sqrdmulh v16.8h, v5.8h, v29.8h
        ldr q17, [x3], #0x10
        ldr q19, [x3], #0x10
        mul v5.8h, v5.8h, v18.8h
        uzp2 v29.8h, v26.8h, v7.8h
        mul v26.8h, v27.8h, v25.8h
        sqrdmulh v4.8h, v27.8h, v28.8h
        mls v5.8h, v16.8h, v6.h[0]
        lsr x4, x4, #1
        sub x4, x4, #0x2

Lmlkem_mulcache_compute_loop_start:
        str q5, [x0], #0x10
        sqrdmulh v22.8h, v29.8h, v17.8h
        ldr q28, [x2], #0x10
        ldur q24, [x1, #-0x10]
        ldr q0, [x1], #0x20
        mls v26.8h, v4.8h, v6.h[0]
        ldur q16, [x1, #-0x10]
        ldr q17, [x3], #0x10
        mul v5.8h, v29.8h, v28.8h
        uzp2 v23.8h, v2.8h, v24.8h
        ldr q18, [x2], #0x10
        mls v5.8h, v22.8h, v6.h[0]
        uzp2 v29.8h, v0.8h, v16.8h
        sqrdmulh v4.8h, v23.8h, v19.8h
        ldr q2, [x1], #0x20
        ldr q19, [x3], #0x10
        str q26, [x0], #0x10
        mul v26.8h, v23.8h, v18.8h
        subs x4, x4, #0x1
        cbnz x4, Lmlkem_mulcache_compute_loop_start
        mls v26.8h, v4.8h, v6.h[0]
        str q5, [x0], #0x10
        ldr q5, [x2], #0x10
        ldur q4, [x1, #-0x10]
        sqrdmulh v16.8h, v29.8h, v17.8h
        ldr q0, [x2], #0x10
        mul v29.8h, v29.8h, v5.8h
        uzp2 v18.8h, v2.8h, v4.8h
        str q26, [x0], #0x10
        sqrdmulh v17.8h, v18.8h, v19.8h
        mls v29.8h, v16.8h, v6.h[0]
        mul v26.8h, v18.8h, v0.8h
        mls v26.8h, v17.8h, v6.h[0]
        str q29, [x0], #0x10
        str q26, [x0], #0x10
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_mulcache_compute)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
