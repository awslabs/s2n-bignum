// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Compress ML-KEM polynomial coefficients to 5 bits
// Inputs a[256] (signed 16-bit words), table[32] (bytes); output r[160] (bytes)
//
// This accepts an array of 256 16-bit numbers assumed to be in the range
// 0 <= a[i] < 3329, computes Compress_5(a[i]) = round(2^5 * a[i] / 3329)
// mod 2^5 from FIPS 203 for each one and packs the 5-bit results into r,
// least significant bits first.
//
// The table argument must point to the 32-byte constant table
// mlk_aarch64_compress_d5_table from mlkem-native (see also our test code):
//
//   https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/compress_d5_table.c
//
// extern void mlkem_compress_d5_arm
//      (uint8_t r[static 160],const int16_t a[static 256],
//       const uint8_t table[static 32]);
//
// Standard ARM ABI: X0 = r, X1 = a, X2 = table
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_compress_d5_arm)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_compress_d5_arm)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_compress_d5_arm)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_compress_d5_arm):
        CFI_START

// This is a verbatim copy of the mlkem-native code at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/mlkem_poly_compress_d5_aarch64_asm.S

        ld1 { v29.16b, v30.16b }, [x2]
        mov x3, #0x4                // =4

Lmlkem_compress_d5_loop_start:
        ld2 { v0.8h, v1.8h }, [x1], #32
        ld2 { v2.8h, v3.8h }, [x1], #32
        ld2 { v4.8h, v5.8h }, [x1], #32
        ld2 { v6.8h, v7.8h }, [x1], #32
        sqrdmulh v0.8h, v0.8h, v29.8h
        sqrdmulh v1.8h, v1.8h, v29.8h
        sqrdmulh v2.8h, v2.8h, v29.8h
        sqrdmulh v3.8h, v3.8h, v29.8h
        sqrdmulh v4.8h, v4.8h, v29.8h
        sqrdmulh v5.8h, v5.8h, v29.8h
        sqrdmulh v6.8h, v6.8h, v29.8h
        sqrdmulh v7.8h, v7.8h, v29.8h
        sli v0.8h, v1.8h, #0x5
        trn2 v16.8h, v0.8h, v0.8h
        sli v0.4s, v16.4s, #0xa
        trn2 v16.4s, v0.4s, v0.4s
        sli v0.2d, v16.2d, #0x14
        sli v2.8h, v3.8h, #0x5
        trn2 v17.8h, v2.8h, v2.8h
        sli v2.4s, v17.4s, #0xa
        trn2 v17.4s, v2.4s, v2.4s
        sli v2.2d, v17.2d, #0x14
        sli v4.8h, v5.8h, #0x5
        trn2 v18.8h, v4.8h, v4.8h
        sli v4.4s, v18.4s, #0xa
        trn2 v18.4s, v4.4s, v4.4s
        sli v4.2d, v18.2d, #0x14
        sli v6.8h, v7.8h, #0x5
        trn2 v19.8h, v6.8h, v6.8h
        sli v6.4s, v19.4s, #0xa
        trn2 v19.4s, v6.4s, v6.4s
        sli v6.2d, v19.2d, #0x14
        tbl v0.16b, { v0.16b }, v30.16b
        tbl v2.16b, { v2.16b }, v30.16b
        tbl v4.16b, { v4.16b }, v30.16b
        tbl v6.16b, { v6.16b }, v30.16b
        ext v20.16b, v0.16b, v2.16b, #0xa
        ext v20.16b, v20.16b, v4.16b, #0x4
        ext v21.16b, v4.16b, v6.16b, #0xa
        st1 { v0.8b }, [x0], #8
        st1 { v20.16b }, [x0], #16
        st1 { v21.16b }, [x0], #16
        subs x3, x3, #0x1
        cbnz x3, Lmlkem_compress_d5_loop_start
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d5_arm)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
