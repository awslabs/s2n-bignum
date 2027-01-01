// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Decompress ML-KEM polynomial coefficients from 5 bits
// Inputs a[160] (bytes), table[112] (bytes); output r[256] (signed 16-bit words)
//
// This unpacks 256 5-bit numbers x[i] from the input array a, least
// significant bits first, and writes Decompress_5(x[i]) =
// round(3329 * x[i] / 2^5) from FIPS 203 to r[i], so 0 <= r[i] < 3329.
//
// The table argument must point to the 112-byte constant table
// mlk_aarch64_decompress_d5_table from mlkem-native (see also our test code):
//
//   https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/decompress_d5_table.c
//
// extern void mlkem_decompress_d5_arm
//      (int16_t r[static 256],const uint8_t a[static 160],
//       const uint8_t table[static 112]);
//
// Standard ARM ABI: X0 = r, X1 = a, X2 = table
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_decompress_d5_arm)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_decompress_d5_arm)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_decompress_d5_arm)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_decompress_d5_arm):
        CFI_START

// This is a verbatim copy of the mlkem-native code at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/mlkem_poly_decompress_d5_aarch64_asm.S

        ld1 { v16.16b, v17.16b, v18.16b, v19.16b }, [x2], #64
        ld1 { v20.16b, v21.16b }, [x2], #32
        ld1 { v22.16b }, [x2]
        mov x3, #0x8                // =8

Lmlkem_decompress_d5_loop_start:
        add x4, x1, #0x4
        ld1 { v0.16b }, [x1]
        ld1 { v1.16b }, [x4]
        add x1, x1, #0x14
        tbl v2.16b, { v0.16b }, v16.16b
        ushl v2.8h, v2.8h, v20.8h
        and v2.16b, v2.16b, v21.16b
        tbl v3.16b, { v0.16b }, v17.16b
        ushl v3.8h, v3.8h, v20.8h
        and v3.16b, v3.16b, v21.16b
        tbl v4.16b, { v0.16b }, v18.16b
        ushl v4.8h, v4.8h, v20.8h
        and v4.16b, v4.16b, v21.16b
        tbl v5.16b, { v1.16b }, v19.16b
        ushl v5.8h, v5.8h, v20.8h
        and v5.16b, v5.16b, v21.16b
        sqrdmulh v2.8h, v2.8h, v22.8h
        sqrdmulh v3.8h, v3.8h, v22.8h
        sqrdmulh v4.8h, v4.8h, v22.8h
        sqrdmulh v5.8h, v5.8h, v22.8h
        stp q2, q3, [x0], #0x40
        stp q4, q5, [x0, #-0x20]
        subs x3, x3, #0x1
        cbnz x3, Lmlkem_decompress_d5_loop_start
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d5_arm)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
