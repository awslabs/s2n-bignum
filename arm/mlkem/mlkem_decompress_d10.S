// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Decompress ML-KEM polynomial coefficients from 10 bits
// Inputs a[320] (bytes), table[80] (bytes); output r[256] (signed 16-bit words)
//
// This unpacks 256 10-bit numbers x[i] from the input array a, least
// significant bits first, and writes Decompress_10(x[i]) =
// round(3329 * x[i] / 2^10) from FIPS 203 to r[i], so 0 <= r[i] < 3329.
//
// The table argument must point to the 80-byte constant table
// mlk_aarch64_decompress_d10_table from mlkem-native (see also our test code):
//
//   https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/decompress_d10_table.c
//
// extern void mlkem_decompress_d10_arm
//      (int16_t r[static 256],const uint8_t a[static 320],
//       const uint8_t table[static 80]);
//
// Standard ARM ABI: X0 = r, X1 = a, X2 = table
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_decompress_d10_arm)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_decompress_d10_arm)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_decompress_d10_arm)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_decompress_d10_arm):
        CFI_START

// This is a verbatim copy of the mlkem-native code at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/mlkem_poly_decompress_d10_aarch64_asm.S

        ld1 { v16.16b, v17.16b, v18.16b, v19.16b }, [x2], #64
        ld1 { v20.16b }, [x2]
        mov x3, #0x8                // =8

Lmlkem_decompress_d10_loop_start:
        add x4, x1, #0xa
        add x5, x1, #0x14
        add x6, x1, #0x18
        ld1 { v0.16b }, [x1]
        ld1 { v1.16b }, [x4]
        ld1 { v2.16b }, [x5]
        ld1 { v3.16b }, [x6]
        add x1, x1, #0x28
        tbl v4.16b, { v0.16b }, v16.16b
        ushl v4.8h, v4.8h, v18.8h
        and v4.16b, v4.16b, v19.16b
        tbl v5.16b, { v1.16b }, v16.16b
        ushl v5.8h, v5.8h, v18.8h
        and v5.16b, v5.16b, v19.16b
        tbl v6.16b, { v2.16b }, v16.16b
        ushl v6.8h, v6.8h, v18.8h
        and v6.16b, v6.16b, v19.16b
        tbl v7.16b, { v3.16b }, v17.16b
        ushl v7.8h, v7.8h, v18.8h
        and v7.16b, v7.16b, v19.16b
        sqrdmulh v4.8h, v4.8h, v20.8h
        sqrdmulh v5.8h, v5.8h, v20.8h
        sqrdmulh v6.8h, v6.8h, v20.8h
        sqrdmulh v7.8h, v7.8h, v20.8h
        stp q4, q5, [x0], #0x40
        stp q6, q7, [x0, #-0x20]
        subs x3, x3, #0x1
        cbnz x3, Lmlkem_decompress_d10_loop_start
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d10_arm)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
