// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Compress ML-KEM polynomial coefficients to 10 bits
// Input a[256] (signed 16-bit words); output r[320] (bytes)
//
// This accepts an array of 256 16-bit numbers assumed to be in the range
// 0 <= a[i] < 3329, computes Compress_10(a[i]) = round(2^10 * a[i] / 3329)
// mod 2^10 from FIPS 203 for each one and packs the 10-bit results into r,
// least significant bits first.
//
// extern void mlkem_compress_d10_arm
//      (uint8_t r[static 320],const int16_t a[static 256]);
//
// Standard ARM ABI: X0 = r, X1 = a
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_compress_d10_arm)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_compress_d10_arm)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_compress_d10_arm)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_compress_d10_arm):
        CFI_START

// This is a verbatim copy of the mlkem-native code at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/mlkem/src/native/aarch64/src/mlkem_poly_compress_d10_aarch64_asm.S

        movi v24.2d, #0000000000000000
        mov x3, #0x6ed0             // =28368
        movk x3, #0x275f, lsl #16
        dup v25.4s, w3
        mov x3, #0x100              // =256
        movk x3, #0x302, lsl #16
        movk x3, #0x804, lsl #32
        movk x3, #0xa09, lsl #48
        mov x4, #0xc0b              // =3083
        movk x4, #0x804, lsl #16
        movk x4, #0xa09, lsl #32
        movk x4, #0xc0b, lsl #48
        dup v26.2d, x3
        dup v16.2d, x4
        zip1 v26.2d, v26.2d, v16.2d
        ldr q0, [x1]
        ldr q1, [x1, #0x10]
        ldr q2, [x1, #0x20]
        ldr q3, [x1, #0x30]
        ldr q4, [x1, #0x40]
        ldr q5, [x1, #0x50]
        ldr q6, [x1, #0x60]
        ldr q7, [x1, #0x70]
        trn2 v16.8h, v0.8h, v24.8h
        trn1 v0.8h, v0.8h, v24.8h
        sqrdmulh v0.4s, v0.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v0.4s, v16.4s, #0xa
        trn2 v16.4s, v0.4s, v24.4s
        sli v0.2d, v16.2d, #0x14
        tbl v0.16b, { v0.16b }, v26.16b
        trn2 v16.8h, v1.8h, v24.8h
        trn1 v1.8h, v1.8h, v24.8h
        sqrdmulh v1.4s, v1.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v1.4s, v16.4s, #0xa
        trn2 v16.4s, v1.4s, v24.4s
        sli v1.2d, v16.2d, #0x14
        tbl v1.16b, { v1.16b }, v26.16b
        trn2 v16.8h, v2.8h, v24.8h
        trn1 v2.8h, v2.8h, v24.8h
        sqrdmulh v2.4s, v2.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v2.4s, v16.4s, #0xa
        trn2 v16.4s, v2.4s, v24.4s
        sli v2.2d, v16.2d, #0x14
        tbl v2.16b, { v2.16b }, v26.16b
        trn2 v16.8h, v3.8h, v24.8h
        trn1 v3.8h, v3.8h, v24.8h
        sqrdmulh v3.4s, v3.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v3.4s, v16.4s, #0xa
        trn2 v16.4s, v3.4s, v24.4s
        sli v3.2d, v16.2d, #0x14
        tbl v3.16b, { v3.16b }, v26.16b
        trn2 v16.8h, v4.8h, v24.8h
        trn1 v4.8h, v4.8h, v24.8h
        sqrdmulh v4.4s, v4.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v4.4s, v16.4s, #0xa
        trn2 v16.4s, v4.4s, v24.4s
        sli v4.2d, v16.2d, #0x14
        tbl v4.16b, { v4.16b }, v26.16b
        trn2 v16.8h, v5.8h, v24.8h
        trn1 v5.8h, v5.8h, v24.8h
        sqrdmulh v5.4s, v5.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v5.4s, v16.4s, #0xa
        trn2 v16.4s, v5.4s, v24.4s
        sli v5.2d, v16.2d, #0x14
        tbl v5.16b, { v5.16b }, v26.16b
        trn2 v16.8h, v6.8h, v24.8h
        trn1 v6.8h, v6.8h, v24.8h
        sqrdmulh v6.4s, v6.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v6.4s, v16.4s, #0xa
        trn2 v16.4s, v6.4s, v24.4s
        sli v6.2d, v16.2d, #0x14
        tbl v6.16b, { v6.16b }, v26.16b
        trn2 v16.8h, v7.8h, v24.8h
        trn1 v7.8h, v7.8h, v24.8h
        sqrdmulh v7.4s, v7.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v7.4s, v16.4s, #0xa
        trn2 v16.4s, v7.4s, v24.4s
        sli v7.2d, v16.2d, #0x14
        tbl v7.16b, { v7.16b }, v26.16b
        ext v17.16b, v6.16b, v7.16b, #0xa
        st1 { v0.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v1.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v2.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v3.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v4.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v5.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v6.16b }, [x0], #16
        sub x0, x0, #0xc
        st1 { v17.16b }, [x0], #16
        ldr q0, [x1, #0x80]
        ldr q1, [x1, #0x90]
        ldr q2, [x1, #0xa0]
        ldr q3, [x1, #0xb0]
        ldr q4, [x1, #0xc0]
        ldr q5, [x1, #0xd0]
        ldr q6, [x1, #0xe0]
        ldr q7, [x1, #0xf0]
        trn2 v16.8h, v0.8h, v24.8h
        trn1 v0.8h, v0.8h, v24.8h
        sqrdmulh v0.4s, v0.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v0.4s, v16.4s, #0xa
        trn2 v16.4s, v0.4s, v24.4s
        sli v0.2d, v16.2d, #0x14
        tbl v0.16b, { v0.16b }, v26.16b
        trn2 v16.8h, v1.8h, v24.8h
        trn1 v1.8h, v1.8h, v24.8h
        sqrdmulh v1.4s, v1.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v1.4s, v16.4s, #0xa
        trn2 v16.4s, v1.4s, v24.4s
        sli v1.2d, v16.2d, #0x14
        tbl v1.16b, { v1.16b }, v26.16b
        trn2 v16.8h, v2.8h, v24.8h
        trn1 v2.8h, v2.8h, v24.8h
        sqrdmulh v2.4s, v2.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v2.4s, v16.4s, #0xa
        trn2 v16.4s, v2.4s, v24.4s
        sli v2.2d, v16.2d, #0x14
        tbl v2.16b, { v2.16b }, v26.16b
        trn2 v16.8h, v3.8h, v24.8h
        trn1 v3.8h, v3.8h, v24.8h
        sqrdmulh v3.4s, v3.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v3.4s, v16.4s, #0xa
        trn2 v16.4s, v3.4s, v24.4s
        sli v3.2d, v16.2d, #0x14
        tbl v3.16b, { v3.16b }, v26.16b
        trn2 v16.8h, v4.8h, v24.8h
        trn1 v4.8h, v4.8h, v24.8h
        sqrdmulh v4.4s, v4.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v4.4s, v16.4s, #0xa
        trn2 v16.4s, v4.4s, v24.4s
        sli v4.2d, v16.2d, #0x14
        tbl v4.16b, { v4.16b }, v26.16b
        trn2 v16.8h, v5.8h, v24.8h
        trn1 v5.8h, v5.8h, v24.8h
        sqrdmulh v5.4s, v5.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v5.4s, v16.4s, #0xa
        trn2 v16.4s, v5.4s, v24.4s
        sli v5.2d, v16.2d, #0x14
        tbl v5.16b, { v5.16b }, v26.16b
        trn2 v16.8h, v6.8h, v24.8h
        trn1 v6.8h, v6.8h, v24.8h
        sqrdmulh v6.4s, v6.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v6.4s, v16.4s, #0xa
        trn2 v16.4s, v6.4s, v24.4s
        sli v6.2d, v16.2d, #0x14
        tbl v6.16b, { v6.16b }, v26.16b
        trn2 v16.8h, v7.8h, v24.8h
        trn1 v7.8h, v7.8h, v24.8h
        sqrdmulh v7.4s, v7.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v7.4s, v16.4s, #0xa
        trn2 v16.4s, v7.4s, v24.4s
        sli v7.2d, v16.2d, #0x14
        tbl v7.16b, { v7.16b }, v26.16b
        ext v17.16b, v6.16b, v7.16b, #0xa
        st1 { v0.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v1.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v2.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v3.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v4.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v5.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v6.16b }, [x0], #16
        sub x0, x0, #0xc
        st1 { v17.16b }, [x0], #16
        ldr q0, [x1, #0x100]
        ldr q1, [x1, #0x110]
        ldr q2, [x1, #0x120]
        ldr q3, [x1, #0x130]
        ldr q4, [x1, #0x140]
        ldr q5, [x1, #0x150]
        ldr q6, [x1, #0x160]
        ldr q7, [x1, #0x170]
        trn2 v16.8h, v0.8h, v24.8h
        trn1 v0.8h, v0.8h, v24.8h
        sqrdmulh v0.4s, v0.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v0.4s, v16.4s, #0xa
        trn2 v16.4s, v0.4s, v24.4s
        sli v0.2d, v16.2d, #0x14
        tbl v0.16b, { v0.16b }, v26.16b
        trn2 v16.8h, v1.8h, v24.8h
        trn1 v1.8h, v1.8h, v24.8h
        sqrdmulh v1.4s, v1.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v1.4s, v16.4s, #0xa
        trn2 v16.4s, v1.4s, v24.4s
        sli v1.2d, v16.2d, #0x14
        tbl v1.16b, { v1.16b }, v26.16b
        trn2 v16.8h, v2.8h, v24.8h
        trn1 v2.8h, v2.8h, v24.8h
        sqrdmulh v2.4s, v2.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v2.4s, v16.4s, #0xa
        trn2 v16.4s, v2.4s, v24.4s
        sli v2.2d, v16.2d, #0x14
        tbl v2.16b, { v2.16b }, v26.16b
        trn2 v16.8h, v3.8h, v24.8h
        trn1 v3.8h, v3.8h, v24.8h
        sqrdmulh v3.4s, v3.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v3.4s, v16.4s, #0xa
        trn2 v16.4s, v3.4s, v24.4s
        sli v3.2d, v16.2d, #0x14
        tbl v3.16b, { v3.16b }, v26.16b
        trn2 v16.8h, v4.8h, v24.8h
        trn1 v4.8h, v4.8h, v24.8h
        sqrdmulh v4.4s, v4.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v4.4s, v16.4s, #0xa
        trn2 v16.4s, v4.4s, v24.4s
        sli v4.2d, v16.2d, #0x14
        tbl v4.16b, { v4.16b }, v26.16b
        trn2 v16.8h, v5.8h, v24.8h
        trn1 v5.8h, v5.8h, v24.8h
        sqrdmulh v5.4s, v5.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v5.4s, v16.4s, #0xa
        trn2 v16.4s, v5.4s, v24.4s
        sli v5.2d, v16.2d, #0x14
        tbl v5.16b, { v5.16b }, v26.16b
        trn2 v16.8h, v6.8h, v24.8h
        trn1 v6.8h, v6.8h, v24.8h
        sqrdmulh v6.4s, v6.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v6.4s, v16.4s, #0xa
        trn2 v16.4s, v6.4s, v24.4s
        sli v6.2d, v16.2d, #0x14
        tbl v6.16b, { v6.16b }, v26.16b
        trn2 v16.8h, v7.8h, v24.8h
        trn1 v7.8h, v7.8h, v24.8h
        sqrdmulh v7.4s, v7.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v7.4s, v16.4s, #0xa
        trn2 v16.4s, v7.4s, v24.4s
        sli v7.2d, v16.2d, #0x14
        tbl v7.16b, { v7.16b }, v26.16b
        ext v17.16b, v6.16b, v7.16b, #0xa
        st1 { v0.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v1.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v2.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v3.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v4.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v5.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v6.16b }, [x0], #16
        sub x0, x0, #0xc
        st1 { v17.16b }, [x0], #16
        ldr q0, [x1, #0x180]
        ldr q1, [x1, #0x190]
        ldr q2, [x1, #0x1a0]
        ldr q3, [x1, #0x1b0]
        ldr q4, [x1, #0x1c0]
        ldr q5, [x1, #0x1d0]
        ldr q6, [x1, #0x1e0]
        ldr q7, [x1, #0x1f0]
        trn2 v16.8h, v0.8h, v24.8h
        trn1 v0.8h, v0.8h, v24.8h
        sqrdmulh v0.4s, v0.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v0.4s, v16.4s, #0xa
        trn2 v16.4s, v0.4s, v24.4s
        sli v0.2d, v16.2d, #0x14
        tbl v0.16b, { v0.16b }, v26.16b
        trn2 v16.8h, v1.8h, v24.8h
        trn1 v1.8h, v1.8h, v24.8h
        sqrdmulh v1.4s, v1.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v1.4s, v16.4s, #0xa
        trn2 v16.4s, v1.4s, v24.4s
        sli v1.2d, v16.2d, #0x14
        tbl v1.16b, { v1.16b }, v26.16b
        trn2 v16.8h, v2.8h, v24.8h
        trn1 v2.8h, v2.8h, v24.8h
        sqrdmulh v2.4s, v2.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v2.4s, v16.4s, #0xa
        trn2 v16.4s, v2.4s, v24.4s
        sli v2.2d, v16.2d, #0x14
        tbl v2.16b, { v2.16b }, v26.16b
        trn2 v16.8h, v3.8h, v24.8h
        trn1 v3.8h, v3.8h, v24.8h
        sqrdmulh v3.4s, v3.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v3.4s, v16.4s, #0xa
        trn2 v16.4s, v3.4s, v24.4s
        sli v3.2d, v16.2d, #0x14
        tbl v3.16b, { v3.16b }, v26.16b
        trn2 v16.8h, v4.8h, v24.8h
        trn1 v4.8h, v4.8h, v24.8h
        sqrdmulh v4.4s, v4.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v4.4s, v16.4s, #0xa
        trn2 v16.4s, v4.4s, v24.4s
        sli v4.2d, v16.2d, #0x14
        tbl v4.16b, { v4.16b }, v26.16b
        trn2 v16.8h, v5.8h, v24.8h
        trn1 v5.8h, v5.8h, v24.8h
        sqrdmulh v5.4s, v5.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v5.4s, v16.4s, #0xa
        trn2 v16.4s, v5.4s, v24.4s
        sli v5.2d, v16.2d, #0x14
        tbl v5.16b, { v5.16b }, v26.16b
        trn2 v16.8h, v6.8h, v24.8h
        trn1 v6.8h, v6.8h, v24.8h
        sqrdmulh v6.4s, v6.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v6.4s, v16.4s, #0xa
        trn2 v16.4s, v6.4s, v24.4s
        sli v6.2d, v16.2d, #0x14
        tbl v6.16b, { v6.16b }, v26.16b
        trn2 v16.8h, v7.8h, v24.8h
        trn1 v7.8h, v7.8h, v24.8h
        sqrdmulh v7.4s, v7.4s, v25.4s
        sqrdmulh v16.4s, v16.4s, v25.4s
        sli v7.4s, v16.4s, #0xa
        trn2 v16.4s, v7.4s, v24.4s
        sli v7.2d, v16.2d, #0x14
        tbl v7.16b, { v7.16b }, v26.16b
        ext v17.16b, v6.16b, v7.16b, #0xa
        st1 { v0.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v1.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v2.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v3.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v4.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v5.16b }, [x0], #16
        sub x0, x0, #0x6
        st1 { v6.16b }, [x0], #16
        sub x0, x0, #0xc
        st1 { v17.16b }, [x0], #16

Lmlkem_compress_d10_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_compress_d10_arm)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
