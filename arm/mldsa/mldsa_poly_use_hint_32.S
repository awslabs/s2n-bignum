// Copyright (c) The mldsa-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Use hint to correct high bits of decomposition (parameter sets 65/87)
// Inputs a[256] (unsigned 32-bit, in [0,Q)), h[256] (hint bits, 0 or 1)
// Output a[256] (in place, unsigned 32-bit, in [0,16))
//
// Implements mld_use_hint for ML-DSA parameter sets 65/87:
//   GAMMA2 = (Q-1)/32 = 261888
//   2*GAMMA2 = 523776
//   Output range: [0, 15]
//
// Algorithm per coefficient:
//   1. Decompose: a1 = round_down(a / 523776), a0 = a - a1*523776
//      If a > 31*GAMMA2 = 8118528, wrap: a1=0, a0=a-Q
//   2. delta = (a0 <= 0) ? -1 : 1
//   3. b = (a1 + delta * h) \& 15
//
// extern void mldsa_poly_use_hint_32
//      (int32_t a[static 256], const int32_t h[static 256]);
//
// Standard ARM ABI: X0 = a, X1 = h
//
// This matches the code in the mldsa-native repository at commit
// 1299d97c, file proofs/hol_light/aarch64/mldsa/mldsa_poly_use_hint_32_aarch64_asm.S
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mldsa_poly_use_hint_32)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mldsa_poly_use_hint_32)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mldsa_poly_use_hint_32)
        .text
        .balign 4

S2N_BN_SYMBOL(mldsa_poly_use_hint_32):
        CFI_START
        mov w4, #0xe001             // =57345
        movk w4, #0x7f, lsl #16
        dup v20.4s, w4
        mov w5, #0xe100             // =57600
        movk w5, #0x7b, lsl #16
        dup v21.4s, w5
        mov w7, #0xfe00             // =65024
        movk w7, #0x7, lsl #16
        dup v22.4s, w7
        mov w11, #0x401             // =1025
        movk w11, #0x4010, lsl #16
        dup v23.4s, w11
        movi v24.4s, #0xf
        mov x3, #0x10               // =16

Lmldsa_poly_use_hint_32_loop:
        ldr q1, [x0, #0x10]
        ldr q2, [x0, #0x20]
        ldr q3, [x0, #0x30]
        ldr q0, [x0]
        ldr q5, [x1, #0x10]
        ldr q6, [x1, #0x20]
        ldr q7, [x1, #0x30]
        ldr q4, [x1], #0x40
        sqdmulh v17.4s, v1.4s, v23.4s
        srshr v17.4s, v17.4s, #0x12
        cmgt v25.4s, v1.4s, v21.4s
        mls v1.4s, v17.4s, v22.4s
        bic v17.16b, v17.16b, v25.16b
        add v1.4s, v1.4s, v25.4s
        cmle v1.4s, v1.4s, #0
        orr v1.4s, #0x1
        mla v17.4s, v1.4s, v5.4s
        and v17.16b, v17.16b, v24.16b
        sqdmulh v18.4s, v2.4s, v23.4s
        srshr v18.4s, v18.4s, #0x12
        cmgt v25.4s, v2.4s, v21.4s
        mls v2.4s, v18.4s, v22.4s
        bic v18.16b, v18.16b, v25.16b
        add v2.4s, v2.4s, v25.4s
        cmle v2.4s, v2.4s, #0
        orr v2.4s, #0x1
        mla v18.4s, v2.4s, v6.4s
        and v18.16b, v18.16b, v24.16b
        sqdmulh v19.4s, v3.4s, v23.4s
        srshr v19.4s, v19.4s, #0x12
        cmgt v25.4s, v3.4s, v21.4s
        mls v3.4s, v19.4s, v22.4s
        bic v19.16b, v19.16b, v25.16b
        add v3.4s, v3.4s, v25.4s
        cmle v3.4s, v3.4s, #0
        orr v3.4s, #0x1
        mla v19.4s, v3.4s, v7.4s
        and v19.16b, v19.16b, v24.16b
        sqdmulh v16.4s, v0.4s, v23.4s
        srshr v16.4s, v16.4s, #0x12
        cmgt v25.4s, v0.4s, v21.4s
        mls v0.4s, v16.4s, v22.4s
        bic v16.16b, v16.16b, v25.16b
        add v0.4s, v0.4s, v25.4s
        cmle v0.4s, v0.4s, #0
        orr v0.4s, #0x1
        mla v16.4s, v0.4s, v4.4s
        and v16.16b, v16.16b, v24.16b
        str q17, [x0, #0x10]
        str q18, [x0, #0x20]
        str q19, [x0, #0x30]
        str q16, [x0], #0x40
        subs x3, x3, #0x1
        b.ne Lmldsa_poly_use_hint_32_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mldsa_poly_use_hint_32)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
