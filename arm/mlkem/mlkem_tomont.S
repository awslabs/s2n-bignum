// Copyright (c) 2024 The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Conversion of ML-KEM polynomial coefficients to Montgomery form
// Input a[256] (signed 16-bit words); output a[256] (signed 16-bit words)
//
// This converts each element of the 256-element array of 16-bit signed
// integers modulo 3329 into Montgomery form, giving a signed result
// satisfying (output[i] == 2^16 * input[i]) (mod 3329), without full
// modular reduction but with |output[i]| < 3329 guaranteed.
//
// extern void mlkem_tomont(int16_t a[static 256]);
//
// Standard ARM ABI: X0 = a
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_tomont)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_tomont)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_tomont)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_tomont):
        CFI_START

// This matches the code in the mlkem-native repository at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/proofs/hol_light/aarch64/mlkem/mlkem_poly_tomont_aarch64_asm.S

        mov w2, #0xd01              // =3329
        dup v4.8h, w2
        mov w2, #-0x414             // =-1044
        dup v2.8h, w2
        mov w2, #-0x2824            // =-10276
        dup v3.8h, w2
        mov x1, #0x8                // =8
        ldr q18, [x0, #0x20]
        ldr q0, [x0, #0x10]
        ldr q16, [x0], #0x40
        sqrdmulh v23.8h, v0.8h, v3.8h
        mul v26.8h, v0.8h, v2.8h
        sqrdmulh v19.8h, v16.8h, v3.8h
        mls v26.8h, v23.8h, v4.h[0]
        mul v29.8h, v16.8h, v2.8h
        ldur q16, [x0, #-0x10]
        mls v29.8h, v19.8h, v4.h[0]
        stur q26, [x0, #-0x30]
        sqrdmulh v26.8h, v18.8h, v3.8h
        mul v18.8h, v18.8h, v2.8h
        stur q29, [x0, #-0x40]
        sqrdmulh v29.8h, v16.8h, v3.8h
        mls v18.8h, v26.8h, v4.h[0]
        sub x1, x1, #0x1

Lmlkem_tomont_loop:
        ldr q19, [x0, #0x10]
        mul v26.8h, v16.8h, v2.8h
        ldr q23, [x0, #0x20]
        ldr q17, [x0], #0x40
        mls v26.8h, v29.8h, v4.h[0]
        ldur q16, [x0, #-0x10]
        sqrdmulh v28.8h, v19.8h, v3.8h
        stur q18, [x0, #-0x60]
        mul v0.8h, v19.8h, v2.8h
        stur q26, [x0, #-0x50]
        sqrdmulh v24.8h, v23.8h, v3.8h
        mul v18.8h, v23.8h, v2.8h
        sqrdmulh v22.8h, v17.8h, v3.8h
        mul v26.8h, v17.8h, v2.8h
        mls v0.8h, v28.8h, v4.h[0]
        mls v26.8h, v22.8h, v4.h[0]
        sqrdmulh v29.8h, v16.8h, v3.8h
        stur q0, [x0, #-0x30]
        mls v18.8h, v24.8h, v4.h[0]
        stur q26, [x0, #-0x40]
        sub x1, x1, #0x1
        cbnz x1, Lmlkem_tomont_loop
        mul v16.8h, v16.8h, v2.8h
        stur q18, [x0, #-0x20]
        mls v16.8h, v29.8h, v4.h[0]
        stur q16, [x0, #-0x10]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_tomont)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
