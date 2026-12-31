// Copyright (c) The mldsa-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Infinity-norm check of polynomial coefficients for ML-DSA
// Returns 1 if any coefficient has absolute value >= bound, 0 otherwise.
// Input a[256] (signed 32-bit words), bound (0 <= bound < 2^31).
//
// extern uint64_t mldsa_chknorm(const int32_t a[static 256], uint64_t bound);
//
// The code keeps a running unsigned maximum of the absolute values and
// compares it against the low 32 bits of bound once at the end.
//
// Standard ARM ABI: X0 = a, X1 = bound; result in X0
//
// This matches the code in the mldsa-native repository at commit
// 1299d97c, file proofs/hol_light/aarch64/mldsa/mldsa_poly_chknorm_aarch64_asm.S
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mldsa_chknorm)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mldsa_chknorm)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mldsa_chknorm)
        .text
        .balign 4

S2N_BN_SYMBOL(mldsa_chknorm):
        CFI_START
        movi v21.16b, #0x0
        mov x2, #0x10               // =16

Lmldsa_poly_chknorm_loop:
        ldp q0, q1, [x0]
        ldp q2, q3, [x0, #0x20]
        add x0, x0, #0x40
        abs v0.4s, v0.4s
        abs v1.4s, v1.4s
        abs v2.4s, v2.4s
        abs v3.4s, v3.4s
        umax v0.4s, v0.4s, v1.4s
        umax v1.4s, v2.4s, v3.4s
        umax v0.4s, v0.4s, v1.4s
        umax v21.4s, v21.4s, v0.4s
        subs x2, x2, #0x1
        b.ne Lmldsa_poly_chknorm_loop
        umaxv s21, v21.4s
        fmov w0, s21
        cmp w0, w1
        cset w0, hs
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mldsa_chknorm)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
