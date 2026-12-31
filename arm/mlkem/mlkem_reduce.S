// Copyright (c) 2024 The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Canonical reduction of polynomial coefficients for ML-KEM
// Input a[256] (signed 16-bit words); output a[256] (signed 16-bit words)
//
// This reduces each element of the 256-element array of 16-bit signed
// integers modulo 3329 with the result being 0 <= r < 3329, in-place.
// This is intended for use when that array represents polynomial
// coefficients for ML-KEM, but that is not relevant to its operation.
//
// extern void mlkem_reduce(int16_t a[static 256]);
//
// Standard ARM ABI: X0 = a
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_reduce)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_reduce)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_reduce)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_reduce):
        CFI_START

// This matches the code in the mlkem-native repository at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/proofs/hol_light/aarch64/mlkem/mlkem_poly_reduce_aarch64_asm.S

        mov w2, #0xd01              // =3329
        dup v3.8h, w2
        mov w2, #0x4ebf             // =20159
        dup v4.8h, w2
        mov x1, #0x8                // =8
        ldr q21, [x0], #0x40
        ldur q18, [x0, #-0x20]
        ldur q0, [x0, #-0x30]
        ldur q5, [x0, #-0x10]
        ldr q26, [x0], #0x40
        sqdmulh v17.8h, v21.8h, v4.h[0]
        sqdmulh v27.8h, v18.8h, v4.h[0]
        sqdmulh v22.8h, v0.8h, v4.h[0]
        srshr v17.8h, v17.8h, #0xb
        sqdmulh v23.8h, v5.8h, v4.h[0]
        srshr v29.8h, v27.8h, #0xb
        mls v21.8h, v17.8h, v3.h[0]
        srshr v17.8h, v22.8h, #0xb
        mls v18.8h, v29.8h, v3.h[0]
        srshr v22.8h, v23.8h, #0xb
        mls v0.8h, v17.8h, v3.h[0]
        sshr v2.8h, v21.8h, #0xf
        mls v5.8h, v22.8h, v3.h[0]
        sshr v29.8h, v18.8h, #0xf
        and v19.16b, v3.16b, v2.16b
        sqdmulh v2.8h, v26.8h, v4.h[0]
        sshr v31.8h, v0.8h, #0xf
        add v17.8h, v21.8h, v19.8h
        and v21.16b, v3.16b, v29.16b
        and v31.16b, v3.16b, v31.16b
        sub x1, x1, #0x2

Lmlkem_reduce_loop_start:
        add v21.8h, v18.8h, v21.8h
        ldur q18, [x0, #-0x20]
        add v25.8h, v0.8h, v31.8h
        ldur q0, [x0, #-0x30]
        stur q21, [x0, #-0x60]
        sshr v28.8h, v5.8h, #0xf
        stur q17, [x0, #-0x80]
        srshr v23.8h, v2.8h, #0xb
        sqdmulh v30.8h, v18.8h, v4.h[0]
        stur q25, [x0, #-0x70]
        and v22.16b, v3.16b, v28.16b
        sqdmulh v7.8h, v0.8h, v4.h[0]
        add v16.8h, v5.8h, v22.8h
        ldur q5, [x0, #-0x10]
        mls v26.8h, v23.8h, v3.h[0]
        stur q16, [x0, #-0x50]
        srshr v6.8h, v30.8h, #0xb
        srshr v1.8h, v7.8h, #0xb
        sqdmulh v19.8h, v5.8h, v4.h[0]
        mls v18.8h, v6.8h, v3.h[0]
        sshr v24.8h, v26.8h, #0xf
        mls v0.8h, v1.8h, v3.h[0]
        and v27.16b, v3.16b, v24.16b
        srshr v29.8h, v19.8h, #0xb
        add v17.8h, v26.8h, v27.8h
        ldr q26, [x0], #0x40
        sshr v1.8h, v18.8h, #0xf
        mls v5.8h, v29.8h, v3.h[0]
        sshr v20.8h, v0.8h, #0xf
        and v21.16b, v3.16b, v1.16b
        and v31.16b, v3.16b, v20.16b
        sqdmulh v2.8h, v26.8h, v4.h[0]
        subs x1, x1, #0x1
        cbnz x1, Lmlkem_reduce_loop_start
        add v28.8h, v0.8h, v31.8h
        ldur q29, [x0, #-0x10]
        add v21.8h, v18.8h, v21.8h
        srshr v18.8h, v2.8h, #0xb
        sshr v2.8h, v5.8h, #0xf
        ldur q16, [x0, #-0x20]
        stur q17, [x0, #-0x80]
        ldur q0, [x0, #-0x30]
        and v2.16b, v3.16b, v2.16b
        sqdmulh v24.8h, v29.8h, v4.h[0]
        stur q28, [x0, #-0x70]
        stur q21, [x0, #-0x60]
        add v31.8h, v5.8h, v2.8h
        sqdmulh v6.8h, v16.8h, v4.h[0]
        stur q31, [x0, #-0x50]
        sqdmulh v17.8h, v0.8h, v4.h[0]
        srshr v22.8h, v24.8h, #0xb
        mls v26.8h, v18.8h, v3.h[0]
        srshr v31.8h, v6.8h, #0xb
        mls v29.8h, v22.8h, v3.h[0]
        srshr v19.8h, v17.8h, #0xb
        mls v16.8h, v31.8h, v3.h[0]
        sshr v7.8h, v26.8h, #0xf
        mls v0.8h, v19.8h, v3.h[0]
        and v5.16b, v3.16b, v7.16b
        sshr v22.8h, v29.8h, #0xf
        add v27.8h, v26.8h, v5.8h
        and v26.16b, v3.16b, v22.16b
        sshr v20.8h, v16.8h, #0xf
        stur q27, [x0, #-0x40]
        and v2.16b, v3.16b, v20.16b
        sshr v23.8h, v0.8h, #0xf
        add v18.8h, v29.8h, v26.8h
        add v31.8h, v16.8h, v2.8h
        and v29.16b, v3.16b, v23.16b
        stur q18, [x0, #-0x10]
        add v25.8h, v0.8h, v29.8h
        stur q31, [x0, #-0x20]
        stur q25, [x0, #-0x30]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_reduce)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
