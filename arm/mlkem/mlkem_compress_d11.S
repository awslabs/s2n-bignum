// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Compress ML-KEM polynomial coefficients to 11 bits
// Input a[256] (signed 16-bit words); output r[352] (bytes)
//
// This accepts an array of 256 16-bit numbers assumed to be in the range
// 0 <= a[i] < 3329, computes Compress_11(a[i]) = round(2^11 * a[i] / 3329)
// mod 2^11 from FIPS 203 for each one and packs the 11-bit results into r,
// least significant bits first.
//
// extern void mlkem_compress_d11_arm
//      (uint8_t r[static 352],const int16_t a[static 256]);
//
// Standard ARM ABI: X0 = r, X1 = a
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_compress_d11_arm)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_compress_d11_arm)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_compress_d11_arm)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_compress_d11_arm):
        CFI_START

// This is a verbatim copy of the mlkem-native code at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/mlkem_poly_compress_d11_aarch64_asm.S

        movi v24.2d, #0000000000000000
        mov x3, #0xdda0             // =56736
        movk x3, #0x4ebe, lsl #16
        dup v25.4s, w3
        ld2 { v0.2d, v1.2d }, [x1], #32
        ld2 { v2.2d, v3.2d }, [x1], #32
        ld2 { v4.2d, v5.2d }, [x1], #32
        ld2 { v6.2d, v7.2d }, [x1], #32
        trn2 v16.8h, v0.8h, v24.8h
        trn1 v0.8h, v0.8h, v24.8h
        sqrdmulh v0.4s, v0.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v0.4s, v16.4s, #0xb
        trn2 v16.4s, v0.4s, v24.4s
        sli v0.2d, v16.2d, #0x16
        trn2 v16.8h, v1.8h, v24.8h
        trn1 v1.8h, v1.8h, v24.8h
        sqrdmulh v1.4s, v1.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v1.4s, v16.4s, #0xb
        trn2 v16.4s, v1.4s, v24.4s
        sli v1.2d, v16.2d, #0x16
        sli v0.2d, v1.2d, #0x2c
        ushr v1.2d, v1.2d, #0x14
        zip1 v17.2d, v0.2d, v1.2d
        zip2 v18.2d, v0.2d, v1.2d
        trn2 v16.8h, v2.8h, v24.8h
        trn1 v2.8h, v2.8h, v24.8h
        sqrdmulh v2.4s, v2.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v2.4s, v16.4s, #0xb
        trn2 v16.4s, v2.4s, v24.4s
        sli v2.2d, v16.2d, #0x16
        trn2 v16.8h, v3.8h, v24.8h
        trn1 v3.8h, v3.8h, v24.8h
        sqrdmulh v3.4s, v3.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v3.4s, v16.4s, #0xb
        trn2 v16.4s, v3.4s, v24.4s
        sli v3.2d, v16.2d, #0x16
        sli v2.2d, v3.2d, #0x2c
        ushr v3.2d, v3.2d, #0x14
        zip1 v19.2d, v2.2d, v3.2d
        zip2 v20.2d, v2.2d, v3.2d
        trn2 v16.8h, v4.8h, v24.8h
        trn1 v4.8h, v4.8h, v24.8h
        sqrdmulh v4.4s, v4.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v4.4s, v16.4s, #0xb
        trn2 v16.4s, v4.4s, v24.4s
        sli v4.2d, v16.2d, #0x16
        trn2 v16.8h, v5.8h, v24.8h
        trn1 v5.8h, v5.8h, v24.8h
        sqrdmulh v5.4s, v5.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v5.4s, v16.4s, #0xb
        trn2 v16.4s, v5.4s, v24.4s
        sli v5.2d, v16.2d, #0x16
        sli v4.2d, v5.2d, #0x2c
        ushr v5.2d, v5.2d, #0x14
        zip1 v21.2d, v4.2d, v5.2d
        zip2 v22.2d, v4.2d, v5.2d
        trn2 v16.8h, v6.8h, v24.8h
        trn1 v6.8h, v6.8h, v24.8h
        sqrdmulh v6.4s, v6.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v6.4s, v16.4s, #0xb
        trn2 v16.4s, v6.4s, v24.4s
        sli v6.2d, v16.2d, #0x16
        trn2 v16.8h, v7.8h, v24.8h
        trn1 v7.8h, v7.8h, v24.8h
        sqrdmulh v7.4s, v7.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v7.4s, v16.4s, #0xb
        trn2 v16.4s, v7.4s, v24.4s
        sli v7.2d, v16.2d, #0x16
        sli v6.2d, v7.2d, #0x2c
        ushr v7.2d, v7.2d, #0x14
        zip1 v23.2d, v6.2d, v7.2d
        zip2 v26.2d, v6.2d, v7.2d
        ext v27.16b, v26.16b, v26.16b, #0x3
        st1 { v17.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v18.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v19.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v20.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v21.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v22.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v23.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v26.8b }, [x0], #8
        sub x0, x0, #0x5
        st1 { v27.8b }, [x0], #8
        ld2 { v0.2d, v1.2d }, [x1], #32
        ld2 { v2.2d, v3.2d }, [x1], #32
        ld2 { v4.2d, v5.2d }, [x1], #32
        ld2 { v6.2d, v7.2d }, [x1], #32
        trn2 v16.8h, v0.8h, v24.8h
        trn1 v0.8h, v0.8h, v24.8h
        sqrdmulh v0.4s, v0.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v0.4s, v16.4s, #0xb
        trn2 v16.4s, v0.4s, v24.4s
        sli v0.2d, v16.2d, #0x16
        trn2 v16.8h, v1.8h, v24.8h
        trn1 v1.8h, v1.8h, v24.8h
        sqrdmulh v1.4s, v1.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v1.4s, v16.4s, #0xb
        trn2 v16.4s, v1.4s, v24.4s
        sli v1.2d, v16.2d, #0x16
        sli v0.2d, v1.2d, #0x2c
        ushr v1.2d, v1.2d, #0x14
        zip1 v17.2d, v0.2d, v1.2d
        zip2 v18.2d, v0.2d, v1.2d
        trn2 v16.8h, v2.8h, v24.8h
        trn1 v2.8h, v2.8h, v24.8h
        sqrdmulh v2.4s, v2.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v2.4s, v16.4s, #0xb
        trn2 v16.4s, v2.4s, v24.4s
        sli v2.2d, v16.2d, #0x16
        trn2 v16.8h, v3.8h, v24.8h
        trn1 v3.8h, v3.8h, v24.8h
        sqrdmulh v3.4s, v3.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v3.4s, v16.4s, #0xb
        trn2 v16.4s, v3.4s, v24.4s
        sli v3.2d, v16.2d, #0x16
        sli v2.2d, v3.2d, #0x2c
        ushr v3.2d, v3.2d, #0x14
        zip1 v19.2d, v2.2d, v3.2d
        zip2 v20.2d, v2.2d, v3.2d
        trn2 v16.8h, v4.8h, v24.8h
        trn1 v4.8h, v4.8h, v24.8h
        sqrdmulh v4.4s, v4.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v4.4s, v16.4s, #0xb
        trn2 v16.4s, v4.4s, v24.4s
        sli v4.2d, v16.2d, #0x16
        trn2 v16.8h, v5.8h, v24.8h
        trn1 v5.8h, v5.8h, v24.8h
        sqrdmulh v5.4s, v5.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v5.4s, v16.4s, #0xb
        trn2 v16.4s, v5.4s, v24.4s
        sli v5.2d, v16.2d, #0x16
        sli v4.2d, v5.2d, #0x2c
        ushr v5.2d, v5.2d, #0x14
        zip1 v21.2d, v4.2d, v5.2d
        zip2 v22.2d, v4.2d, v5.2d
        trn2 v16.8h, v6.8h, v24.8h
        trn1 v6.8h, v6.8h, v24.8h
        sqrdmulh v6.4s, v6.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v6.4s, v16.4s, #0xb
        trn2 v16.4s, v6.4s, v24.4s
        sli v6.2d, v16.2d, #0x16
        trn2 v16.8h, v7.8h, v24.8h
        trn1 v7.8h, v7.8h, v24.8h
        sqrdmulh v7.4s, v7.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v7.4s, v16.4s, #0xb
        trn2 v16.4s, v7.4s, v24.4s
        sli v7.2d, v16.2d, #0x16
        sli v6.2d, v7.2d, #0x2c
        ushr v7.2d, v7.2d, #0x14
        zip1 v23.2d, v6.2d, v7.2d
        zip2 v26.2d, v6.2d, v7.2d
        ext v27.16b, v26.16b, v26.16b, #0x3
        st1 { v17.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v18.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v19.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v20.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v21.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v22.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v23.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v26.8b }, [x0], #8
        sub x0, x0, #0x5
        st1 { v27.8b }, [x0], #8
        ld2 { v0.2d, v1.2d }, [x1], #32
        ld2 { v2.2d, v3.2d }, [x1], #32
        ld2 { v4.2d, v5.2d }, [x1], #32
        ld2 { v6.2d, v7.2d }, [x1], #32
        trn2 v16.8h, v0.8h, v24.8h
        trn1 v0.8h, v0.8h, v24.8h
        sqrdmulh v0.4s, v0.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v0.4s, v16.4s, #0xb
        trn2 v16.4s, v0.4s, v24.4s
        sli v0.2d, v16.2d, #0x16
        trn2 v16.8h, v1.8h, v24.8h
        trn1 v1.8h, v1.8h, v24.8h
        sqrdmulh v1.4s, v1.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v1.4s, v16.4s, #0xb
        trn2 v16.4s, v1.4s, v24.4s
        sli v1.2d, v16.2d, #0x16
        sli v0.2d, v1.2d, #0x2c
        ushr v1.2d, v1.2d, #0x14
        zip1 v17.2d, v0.2d, v1.2d
        zip2 v18.2d, v0.2d, v1.2d
        trn2 v16.8h, v2.8h, v24.8h
        trn1 v2.8h, v2.8h, v24.8h
        sqrdmulh v2.4s, v2.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v2.4s, v16.4s, #0xb
        trn2 v16.4s, v2.4s, v24.4s
        sli v2.2d, v16.2d, #0x16
        trn2 v16.8h, v3.8h, v24.8h
        trn1 v3.8h, v3.8h, v24.8h
        sqrdmulh v3.4s, v3.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v3.4s, v16.4s, #0xb
        trn2 v16.4s, v3.4s, v24.4s
        sli v3.2d, v16.2d, #0x16
        sli v2.2d, v3.2d, #0x2c
        ushr v3.2d, v3.2d, #0x14
        zip1 v19.2d, v2.2d, v3.2d
        zip2 v20.2d, v2.2d, v3.2d
        trn2 v16.8h, v4.8h, v24.8h
        trn1 v4.8h, v4.8h, v24.8h
        sqrdmulh v4.4s, v4.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v4.4s, v16.4s, #0xb
        trn2 v16.4s, v4.4s, v24.4s
        sli v4.2d, v16.2d, #0x16
        trn2 v16.8h, v5.8h, v24.8h
        trn1 v5.8h, v5.8h, v24.8h
        sqrdmulh v5.4s, v5.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v5.4s, v16.4s, #0xb
        trn2 v16.4s, v5.4s, v24.4s
        sli v5.2d, v16.2d, #0x16
        sli v4.2d, v5.2d, #0x2c
        ushr v5.2d, v5.2d, #0x14
        zip1 v21.2d, v4.2d, v5.2d
        zip2 v22.2d, v4.2d, v5.2d
        trn2 v16.8h, v6.8h, v24.8h
        trn1 v6.8h, v6.8h, v24.8h
        sqrdmulh v6.4s, v6.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v6.4s, v16.4s, #0xb
        trn2 v16.4s, v6.4s, v24.4s
        sli v6.2d, v16.2d, #0x16
        trn2 v16.8h, v7.8h, v24.8h
        trn1 v7.8h, v7.8h, v24.8h
        sqrdmulh v7.4s, v7.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v7.4s, v16.4s, #0xb
        trn2 v16.4s, v7.4s, v24.4s
        sli v7.2d, v16.2d, #0x16
        sli v6.2d, v7.2d, #0x2c
        ushr v7.2d, v7.2d, #0x14
        zip1 v23.2d, v6.2d, v7.2d
        zip2 v26.2d, v6.2d, v7.2d
        ext v27.16b, v26.16b, v26.16b, #0x3
        st1 { v17.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v18.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v19.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v20.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v21.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v22.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v23.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v26.8b }, [x0], #8
        sub x0, x0, #0x5
        st1 { v27.8b }, [x0], #8
        ld2 { v0.2d, v1.2d }, [x1], #32
        ld2 { v2.2d, v3.2d }, [x1], #32
        ld2 { v4.2d, v5.2d }, [x1], #32
        ld2 { v6.2d, v7.2d }, [x1], #32
        trn2 v16.8h, v0.8h, v24.8h
        trn1 v0.8h, v0.8h, v24.8h
        sqrdmulh v0.4s, v0.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v0.4s, v16.4s, #0xb
        trn2 v16.4s, v0.4s, v24.4s
        sli v0.2d, v16.2d, #0x16
        trn2 v16.8h, v1.8h, v24.8h
        trn1 v1.8h, v1.8h, v24.8h
        sqrdmulh v1.4s, v1.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v1.4s, v16.4s, #0xb
        trn2 v16.4s, v1.4s, v24.4s
        sli v1.2d, v16.2d, #0x16
        sli v0.2d, v1.2d, #0x2c
        ushr v1.2d, v1.2d, #0x14
        zip1 v17.2d, v0.2d, v1.2d
        zip2 v18.2d, v0.2d, v1.2d
        trn2 v16.8h, v2.8h, v24.8h
        trn1 v2.8h, v2.8h, v24.8h
        sqrdmulh v2.4s, v2.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v2.4s, v16.4s, #0xb
        trn2 v16.4s, v2.4s, v24.4s
        sli v2.2d, v16.2d, #0x16
        trn2 v16.8h, v3.8h, v24.8h
        trn1 v3.8h, v3.8h, v24.8h
        sqrdmulh v3.4s, v3.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v3.4s, v16.4s, #0xb
        trn2 v16.4s, v3.4s, v24.4s
        sli v3.2d, v16.2d, #0x16
        sli v2.2d, v3.2d, #0x2c
        ushr v3.2d, v3.2d, #0x14
        zip1 v19.2d, v2.2d, v3.2d
        zip2 v20.2d, v2.2d, v3.2d
        trn2 v16.8h, v4.8h, v24.8h
        trn1 v4.8h, v4.8h, v24.8h
        sqrdmulh v4.4s, v4.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v4.4s, v16.4s, #0xb
        trn2 v16.4s, v4.4s, v24.4s
        sli v4.2d, v16.2d, #0x16
        trn2 v16.8h, v5.8h, v24.8h
        trn1 v5.8h, v5.8h, v24.8h
        sqrdmulh v5.4s, v5.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v5.4s, v16.4s, #0xb
        trn2 v16.4s, v5.4s, v24.4s
        sli v5.2d, v16.2d, #0x16
        sli v4.2d, v5.2d, #0x2c
        ushr v5.2d, v5.2d, #0x14
        zip1 v21.2d, v4.2d, v5.2d
        zip2 v22.2d, v4.2d, v5.2d
        trn2 v16.8h, v6.8h, v24.8h
        trn1 v6.8h, v6.8h, v24.8h
        sqrdmulh v6.4s, v6.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v6.4s, v16.4s, #0xb
        trn2 v16.4s, v6.4s, v24.4s
        sli v6.2d, v16.2d, #0x16
        trn2 v16.8h, v7.8h, v24.8h
        trn1 v7.8h, v7.8h, v24.8h
        sqrdmulh v7.4s, v7.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v7.4s, v16.4s, #0xb
        trn2 v16.4s, v7.4s, v24.4s
        sli v7.2d, v16.2d, #0x16
        sli v6.2d, v7.2d, #0x2c
        ushr v7.2d, v7.2d, #0x14
        zip1 v23.2d, v6.2d, v7.2d
        zip2 v26.2d, v6.2d, v7.2d
        ext v27.16b, v26.16b, v26.16b, #0x3
        st1 { v17.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v18.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v19.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v20.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v21.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v22.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v23.16b }, [x0], #16
        sub x0, x0, #0x5
        st1 { v26.8b }, [x0], #8
        sub x0, x0, #0x5
        st1 { v27.8b }, [x0], #8

Lmlkem_compress_d11_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d11_arm)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
