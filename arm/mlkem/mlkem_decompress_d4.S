// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Decompress ML-KEM polynomial coefficients from 4 bits
// Inputs a[128] (bytes), table[32] (bytes); output r[256] (signed 16-bit words)
//
// This unpacks 256 4-bit numbers x[i] from the input array a, least
// significant bits first, and writes Decompress_4(x[i]) =
// round(3329 * x[i] / 2^4) from FIPS 203 to r[i], so 0 <= r[i] < 3329.
//
// The table argument must point to the 32-byte constant table
// mlk_aarch64_decompress_d4_table from mlkem-native (see also our test code):
//
//   https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/decompress_d4_table.c
//
// extern void mlkem_decompress_d4_arm
//      (int16_t r[static 256],const uint8_t a[static 128],
//       const uint8_t table[static 32]);
//
// Standard ARM ABI: X0 = r, X1 = a, X2 = table
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_decompress_d4_arm)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_decompress_d4_arm)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_decompress_d4_arm)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_decompress_d4_arm):
        CFI_START

// This is a verbatim copy of the mlkem-native code at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/mlkem_poly_decompress_d4_aarch64_asm.S

        ld1 { v17.16b, v18.16b }, [x2]
        movi v19.16b, #0xf
        mov x3, #0x8                // =8

Lmlkem_decompress_d4_loop_start:
        ld1 { v0.16b }, [x1], #16
        and v1.16b, v0.16b, v19.16b
        ushr v2.16b, v0.16b, #0x4
        zip1 v3.16b, v1.16b, v2.16b
        zip2 v16.16b, v1.16b, v2.16b
        tbl v4.16b, { v17.16b }, v3.16b
        tbl v5.16b, { v18.16b }, v3.16b
        tbl v6.16b, { v17.16b }, v16.16b
        tbl v7.16b, { v18.16b }, v16.16b
        st2 { v4.16b, v5.16b }, [x0], #32
        st2 { v6.16b, v7.16b }, [x0], #32
        subs x3, x3, #0x1
        cbnz x3, Lmlkem_decompress_d4_loop_start
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_decompress_d4_arm)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
