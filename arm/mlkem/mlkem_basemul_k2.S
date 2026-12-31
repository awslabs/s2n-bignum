// Copyright (c) 2024 The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Scalar product of 2-element polynomial vectors in NTT domain, with mulcache
// Inputs a[512], b[512], bt[256] (signed 16-bit words); output r[256] (signed 16-bit words)
//
// The inputs a and b are considered as 2-element vectors of linear
// polynomials in the NTT domain (in Montgomery form), and the bt
// argument an analogous 2-element vector of mulcaches for the bi:
//
//   a0 = a[0..255], a1 = a[256..511]
//   b0 = b[0..255], b1 = b[256..511]
//   bt0 = bt[0..127], bt1 = bt[128..255]
//
// Scalar multiplication of those 2-element vectors is performed,
// with base multiplication in Fq[X]/(X^2-zeta^i'), with zeta^i'
// being a power of zeta = 17, with i bit-reversed as used for NTTs,
// making use of the mulcache for optimization.
//
// All input elements are assumed <= 2^12 and the bts are
// assumed to be as computed by mlkem_mulcache_compute.
//
// extern void mlkem_basemul_k2
//      (int16_t r[static 256],const int16_t a[static 512],
//       const int16_t b[static 512], const int16_t bt[static 256]);
//
// Standard ARM ABI: X0 = r, X1 = a, X2 = b, X3 = bt
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_basemul_k2)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_basemul_k2)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_basemul_k2)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_basemul_k2):
        CFI_START

// This matches the code in the mlkem-native repository at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/proofs/hol_light/aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S

        CFI_DEC_SP(64)
        CFI_STACKSAVE2(d8,d9,0)
        CFI_STACKSAVE2(d10,d11,16)
        CFI_STACKSAVE2(d12,d13,32)
        CFI_STACKSAVE2(d14,d15,48)
        mov w14, #0xd01             // =3329
        dup v0.8h, w14
        mov w14, #0xcff             // =3327
        dup v2.8h, w14
        add x4, x1, #0x200
        add x5, x2, #0x200
        add x6, x3, #0x100
        mov x13, #0x10              // =16
        ldr q12, [x1], #0x20
        ldur q9, [x1, #-0x10]
        ldr q22, [x2], #0x20
        ldur q30, [x2, #-0x10]
        ldr q6, [x5], #0x20
        ldr q7, [x4, #0x10]
        ldr q8, [x4], #0x20
        ldur q23, [x5, #-0x10]
        uzp1 v16.8h, v12.8h, v9.8h
        uzp2 v14.8h, v12.8h, v9.8h
        uzp2 v13.8h, v22.8h, v30.8h
        uzp1 v18.8h, v22.8h, v30.8h
        ld1 { v27.8h }, [x3], #16
        ld1 { v17.8h }, [x6], #16
        smull2 v4.4s, v16.8h, v18.8h
        ldr q31, [x1, #0x10]
        smull v19.4s, v16.4h, v13.4h
        ldr q24, [x1], #0x20
        smlal v19.4s, v14.4h, v18.4h
        ldr q22, [x2], #0x20
        smlal2 v4.4s, v14.8h, v27.8h
        uzp2 v5.8h, v6.8h, v23.8h
        smull2 v29.4s, v16.8h, v13.8h
        uzp2 v26.8h, v8.8h, v7.8h
        smlal2 v29.4s, v14.8h, v18.8h
        uzp1 v30.8h, v24.8h, v31.8h
        uzp1 v8.8h, v8.8h, v7.8h
        smull v11.4s, v16.4h, v18.4h
        smlal v11.4s, v14.4h, v27.4h
        ldur q1, [x2, #-0x10]
        uzp1 v28.8h, v6.8h, v23.8h
        smlal2 v29.4s, v8.8h, v5.8h
        ldr q25, [x5], #0x20
        smlal v19.4s, v8.4h, v5.4h
        ldr q3, [x4, #0x10]
        smlal2 v29.4s, v26.8h, v28.8h
        uzp1 v27.8h, v22.8h, v1.8h
        smlal v19.4s, v26.4h, v28.4h
        ldr q12, [x4], #0x20
        smlal2 v4.4s, v8.8h, v28.8h
        ldur q21, [x5, #-0x10]
        smlal2 v4.4s, v26.8h, v17.8h
        smlal v11.4s, v8.4h, v28.4h
        ld1 { v15.8h }, [x6], #16
        smlal v11.4s, v26.4h, v17.4h
        ld1 { v20.8h }, [x3], #16
        uzp1 v28.8h, v19.8h, v29.8h
        smull2 v23.4s, v30.8h, v27.8h
        smull v26.4s, v30.4h, v27.4h
        uzp2 v16.8h, v22.8h, v1.8h
        mul v28.8h, v28.8h, v2.8h
        uzp1 v10.8h, v11.8h, v4.8h
        smull2 v8.4s, v30.8h, v16.8h
        mul v13.8h, v10.8h, v2.8h
        smlal v19.4s, v28.4h, v0.4h
        smlal2 v29.4s, v28.8h, v0.8h
        smull v18.4s, v30.4h, v16.4h
        uzp1 v30.8h, v25.8h, v21.8h
        smlal v11.4s, v13.4h, v0.4h
        uzp2 v6.8h, v24.8h, v31.8h
        uzp1 v16.8h, v12.8h, v3.8h
        smlal2 v4.4s, v13.8h, v0.8h
        uzp2 v17.8h, v25.8h, v21.8h
        smlal2 v8.4s, v6.8h, v27.8h
        uzp2 v12.8h, v12.8h, v3.8h
        smlal v18.4s, v6.4h, v27.4h
        uzp2 v9.8h, v19.8h, v29.8h
        smlal2 v8.4s, v16.8h, v17.8h
        smlal2 v8.4s, v12.8h, v30.8h
        uzp2 v19.8h, v11.8h, v4.8h
        sub x13, x13, #0x2

Lmlkem_basemul_k2_loop_start:
        smlal v18.4s, v16.4h, v17.4h
        ldr q7, [x4], #0x20
        ldr q10, [x2, #0x10]
        smlal v18.4s, v12.4h, v30.4h
        smlal2 v23.4s, v6.8h, v20.8h
        ldr q14, [x2], #0x20
        smlal2 v23.4s, v16.8h, v30.8h
        zip1 v25.8h, v19.8h, v9.8h
        zip2 v3.8h, v19.8h, v9.8h
        smlal2 v23.4s, v12.8h, v15.8h
        smlal v26.4s, v6.4h, v20.4h
        uzp1 v5.8h, v18.8h, v8.8h
        uzp2 v21.8h, v14.8h, v10.8h
        smlal v26.4s, v16.4h, v30.4h
        str q25, [x0], #0x20
        mul v29.8h, v5.8h, v2.8h
        uzp1 v24.8h, v14.8h, v10.8h
        stur q3, [x0, #-0x10]
        smlal v26.4s, v12.4h, v15.4h
        ld1 { v15.8h }, [x6], #16
        ldr q28, [x1, #0x10]
        ldr q11, [x1], #0x20
        ldr q13, [x5], #0x20
        ldur q27, [x4, #-0x10]
        smlal2 v8.4s, v29.8h, v0.8h
        ldur q22, [x5, #-0x10]
        smlal v18.4s, v29.4h, v0.4h
        uzp1 v4.8h, v26.8h, v23.8h
        uzp1 v1.8h, v11.8h, v28.8h
        uzp2 v6.8h, v11.8h, v28.8h
        uzp1 v16.8h, v7.8h, v27.8h
        mul v31.8h, v4.8h, v2.8h
        uzp2 v17.8h, v13.8h, v22.8h
        ld1 { v20.8h }, [x3], #16
        uzp2 v9.8h, v18.8h, v8.8h
        smull2 v8.4s, v1.8h, v21.8h
        uzp1 v30.8h, v13.8h, v22.8h
        smlal2 v8.4s, v6.8h, v24.8h
        smlal2 v8.4s, v16.8h, v17.8h
        uzp2 v12.8h, v7.8h, v27.8h
        smlal v26.4s, v31.4h, v0.4h
        smlal2 v23.4s, v31.8h, v0.8h
        smull v18.4s, v1.4h, v21.4h
        smlal v18.4s, v6.4h, v24.4h
        smlal2 v8.4s, v12.8h, v30.8h
        uzp2 v19.8h, v26.8h, v23.8h
        smull2 v23.4s, v1.8h, v24.8h
        smull v26.4s, v1.4h, v24.4h
        subs x13, x13, #0x1
        cbnz x13, Lmlkem_basemul_k2_loop_start
        smlal v26.4s, v6.4h, v20.4h
        smlal2 v23.4s, v6.8h, v20.8h
        smlal v26.4s, v16.4h, v30.4h
        smlal2 v23.4s, v16.8h, v30.8h
        smlal v26.4s, v12.4h, v15.4h
        smlal2 v23.4s, v12.8h, v15.8h
        smlal v18.4s, v16.4h, v17.4h
        smlal v18.4s, v12.4h, v30.4h
        zip1 v12.8h, v19.8h, v9.8h
        str q12, [x0], #0x20
        uzp1 v12.8h, v26.8h, v23.8h
        mul v6.8h, v12.8h, v2.8h
        uzp1 v12.8h, v18.8h, v8.8h
        mul v12.8h, v12.8h, v2.8h
        smlal v26.4s, v6.4h, v0.4h
        smlal2 v23.4s, v6.8h, v0.8h
        smlal2 v8.4s, v12.8h, v0.8h
        smlal v18.4s, v12.4h, v0.4h
        zip2 v12.8h, v19.8h, v9.8h
        uzp2 v6.8h, v26.8h, v23.8h
        stur q12, [x0, #-0x10]
        uzp2 v12.8h, v18.8h, v8.8h
        zip2 v1.8h, v6.8h, v12.8h
        zip1 v12.8h, v6.8h, v12.8h
        str q1, [x0, #0x10]
        str q12, [x0], #0x20
        CFI_STACKLOAD2(d8,d9,0)
        CFI_STACKLOAD2(d10,d11,16)
        CFI_STACKLOAD2(d12,d13,32)
        CFI_STACKLOAD2(d14,d15,48)
        CFI_INC_SP(64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_basemul_k2)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
