// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Compress ML-KEM polynomial coefficients to 4 bits
// Input a[256] (signed 16-bit words); output r[128] (bytes)
//
// This accepts an array of 256 16-bit numbers assumed to be in the range
// 0 <= a[i] < 3329, computes Compress_4(a[i]) = round(2^4 * a[i] / 3329)
// mod 2^4 from FIPS 203 for each one and packs the 4-bit results into r,
// least significant bits first.
//
// extern void mlkem_compress_d4_arm
//      (uint8_t r[static 128],const int16_t a[static 256]);
//
// Standard ARM ABI: X0 = r, X1 = a
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_compress_d4_arm)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_compress_d4_arm)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_compress_d4_arm)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_compress_d4_arm):
        CFI_START

// This is a verbatim copy of the mlkem-native code at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/mlkem_poly_compress_d4_aarch64_asm.S

        mov w3, #0x9d8              // =2520
        dup v24.8h, w3
        movi v25.16b, #0x8
        mov x2, #0x4                // =4

Lmlkem_compress_d4_loop_start:
        ldp q0, q1, [x1], #0x80
        ldp q2, q3, [x1, #-0x60]
        ldp q4, q5, [x1, #-0x40]
        ldp q6, q7, [x1, #-0x20]
        sqdmulh v0.8h, v0.8h, v24.8h
        sqdmulh v1.8h, v1.8h, v24.8h
        sqdmulh v2.8h, v2.8h, v24.8h
        sqdmulh v3.8h, v3.8h, v24.8h
        sqdmulh v4.8h, v4.8h, v24.8h
        sqdmulh v5.8h, v5.8h, v24.8h
        sqdmulh v6.8h, v6.8h, v24.8h
        sqdmulh v7.8h, v7.8h, v24.8h
        uzp1 v16.16b, v0.16b, v1.16b
        uzp1 v17.16b, v2.16b, v3.16b
        uzp1 v20.16b, v16.16b, v17.16b
        uzp2 v21.16b, v16.16b, v17.16b
        uzp1 v18.16b, v4.16b, v5.16b
        uzp1 v19.16b, v6.16b, v7.16b
        uzp1 v22.16b, v18.16b, v19.16b
        uzp2 v23.16b, v18.16b, v19.16b
        add v20.16b, v20.16b, v25.16b
        add v21.16b, v21.16b, v25.16b
        sri v21.16b, v20.16b, #0x4
        add v22.16b, v22.16b, v25.16b
        add v23.16b, v23.16b, v25.16b
        sri v23.16b, v22.16b, #0x4
        st1 { v21.16b }, [x0], #16
        st1 { v23.16b }, [x0], #16
        subs x2, x2, #0x1
        cbnz x2, Lmlkem_compress_d4_loop_start
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d4_arm)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
