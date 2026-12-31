// Copyright (c) The mldsa-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Rejection sampling with eta=2 for ML-DSA (parameter sets 44/87).
//
// Extracts up to 256 coefficients in the range [-2, 2] from a buffer of
// SHAKE256 output bytes. Each input byte contributes two 4-bit nibbles; a
// nibble is accepted iff its value is < 15 (rejection sampling for uniform
// distribution on {0, ..., 14}), and the accepted value n is mapped to
// (2 - n mod 5) stored as int32. Uses a 256-entry lookup table (table[i] is a
// 16-byte TBL index permutation for the 8-bit acceptance mask i) to
// compact accepted nibbles via NEON TBL.
//
// Inputs:
//   r[256]    (int32_t, output)  — sampled coefficients; only the first
//                                  (return value) entries are written
//   buf       (const uint8_t*)   — SHAKE256 output, buflen bytes
//   buflen    (uint64_t)         — number of bytes in buf (must be 8-divisible,
//                                  >= 8)
//   table[4096] (const uint8_t*) — 256 × 16-byte TBL permutation table
//
// Output:
//   return value (uint64_t)       — number of coefficients written (<= 256)
//
// extern uint64_t mldsa_rej_uniform_eta2_VARIABLE_TIME
//      (int32_t r[static 256], const uint8_t *buf, uint64_t buflen,
//       const uint8_t table[static 4096]);
//
// Standard ARM ABI: X0 = r, X1 = buf, X2 = buflen, X3 = table
// Uses no stack.
//
// This matches the code in the mldsa-native repository at commit
// 1299d97c, file proofs/hol_light/aarch64/mldsa/mldsa_rej_uniform_eta2_aarch64_asm.S
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mldsa_rej_uniform_eta2_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mldsa_rej_uniform_eta2_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mldsa_rej_uniform_eta2_VARIABLE_TIME)
        .text
        .balign 4

S2N_BN_SYMBOL(mldsa_rej_uniform_eta2_VARIABLE_TIME):
        CFI_START
        mov x5, #0x101              // =257
        movk x5, #0x102, lsl #16
        movk x5, #0x104, lsl #32
        movk x5, #0x108, lsl #48
        mov v31.d[0], x5
        mov x5, #0x110              // =272
        movk x5, #0x120, lsl #16
        movk x5, #0x140, lsl #32
        movk x5, #0x180, lsl #48
        mov v31.d[1], x5
        mov x5, #0x100              // =256
        movk x5, #0x302, lsl #16
        movk x5, #0x4, lsl #32
        movk x5, #0x201, lsl #48
        mov v1.d[0], x5
        mov x5, #0x403              // =1027
        movk x5, #0x100, lsl #16
        movk x5, #0x302, lsl #32
        movk x5, #0x4, lsl #48
        mov v1.d[1], x5
        movi v30.16b, #0xf
        movi v7.8h, #0x2
        movi v29.8b, #0xf
        mov x4, #0x100              // =256

Lmldsa_rej_uniform_eta2_loop:
        ld1 { v0.8b }, [x1], #8
        and v2.8b, v0.8b, v29.8b
        ushr v3.8b, v0.8b, #0x4
        zip1 v6.16b, v2.16b, v3.16b
        cmhi v4.16b, v30.16b, v6.16b
        sshll2 v5.8h, v4.16b, #0x0
        sshll v4.8h, v4.8b, #0x0
        and v4.16b, v4.16b, v31.16b
        and v5.16b, v5.16b, v31.16b
        uaddlv s20, v4.8h
        uaddlv s21, v5.8h
        fmov x12, d20
        fmov x13, d21
        and x14, x12, #0xff
        and x15, x13, #0xff
        lsr x12, x12, #8
        lsr x13, x13, #8
        ldr q24, [x3, x14, lsl #4]
        ldr q25, [x3, x15, lsl #4]
        tbl v6.16b, { v1.16b }, v6.16b
        ushll v16.8h, v6.8b, #0x0
        ushll2 v18.8h, v6.16b, #0x0
        tbl v16.16b, { v16.16b }, v24.16b
        tbl v18.16b, { v18.16b }, v25.16b
        usubl2 v17.4s, v7.8h, v16.8h
        usubl v16.4s, v7.4h, v16.4h
        usubl2 v19.4s, v7.8h, v18.8h
        usubl v18.4s, v7.4h, v18.4h
        cmp x4, #0x10
        b.ls Lmldsa_rej_uniform_eta2_tail
        st1 { v16.4s, v17.4s }, [x0]
        add x0, x0, x12, lsl #2
        st1 { v18.4s, v19.4s }, [x0]
        add x0, x0, x13, lsl #2
        sub x4, x4, x12
        sub x4, x4, x13

Lmldsa_rej_uniform_eta2_next:
        subs x2, x2, #0x8
        b.ne Lmldsa_rej_uniform_eta2_loop
        b Lmldsa_rej_uniform_eta2_return

Lmldsa_rej_uniform_eta2_tail:
        mov x6, #0x2                // =2

Lmldsa_rej_uniform_eta2_store_group:
        cmp x4, #0x8
        b.lo Lmldsa_rej_uniform_eta2_store_partial
        st1 { v16.4s, v17.4s }, [x0]
        b Lmldsa_rej_uniform_eta2_stored

Lmldsa_rej_uniform_eta2_store_partial:
        mov x7, x0
        tbz w4, #0x2, Lmldsa_rej_uniform_eta2_store_two
        st1 { v16.4s }, [x7], #16
        mov v16.16b, v17.16b

Lmldsa_rej_uniform_eta2_store_two:
        tbz w4, #0x1, Lmldsa_rej_uniform_eta2_store_one
        st1 { v16.2s }, [x7], #8
        ext v16.16b, v16.16b, v16.16b, #0x8

Lmldsa_rej_uniform_eta2_store_one:
        tbz w4, #0x0, Lmldsa_rej_uniform_eta2_stored
        str s16, [x7]

Lmldsa_rej_uniform_eta2_stored:
        subs x4, x4, x12
        b.ls Lmldsa_rej_uniform_eta2_full
        add x0, x0, x12, lsl #2
        subs x6, x6, #0x1
        b.eq Lmldsa_rej_uniform_eta2_next
        mov v16.16b, v18.16b
        mov v17.16b, v19.16b
        mov x12, x13
        b Lmldsa_rej_uniform_eta2_store_group

Lmldsa_rej_uniform_eta2_full:
        mov x4, #0x0                // =0

Lmldsa_rej_uniform_eta2_return:
        mov x0, #0x100              // =256
        sub x0, x0, x4
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mldsa_rej_uniform_eta2_VARIABLE_TIME)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
