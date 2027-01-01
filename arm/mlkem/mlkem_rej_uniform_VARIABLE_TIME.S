// Copyright (c) 2024 The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ----------------------------------------------------------------------------
// Uniform rejection sampling for ML-KEM
// Inputs *buf (unsigned bytes), buflen, table (unsigned bytes); output r[256] (signed 16-bit words), return
//
// extern uint64_t mlkem_rej_uniform_VARIABLE_TIME
//                     (int16_t r[S2N_BIGNUM_STATIC 256],
//                      const uint8_t *buf,uint64_t buflen,
//                      const uint8_t *table);
//
// Interprets the input buffer as packed 12-bit numbers with a length of
// buflen bytes, assumed to be a multiple of 24. Fills the output array
// with those numbers from the packed buffer that are < 3329, in the order
// of appearance, returning the total number of entries written, with a
// maximum of 256. The table argument is a specific precomputed table of
// constants that is defined in this file (see also our test code):
//
//   https://github.com/pq-code-package/mlkem-native/blob/main/mlkem/src/native/aarch64/src/rej_uniform_table.c
//
// Unique (at the moment) among s2n-bignum functions this is *not* a
// constant-time function. The time taken depends not only on the
// buffer size "buflen", but also how many elements of the buffer are
// needed to provide the 256 entries for the output.
//
// Standard ARM ABI: X0 = r, X1 = buf, X2 = buflen, X3 = table
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(mlkem_rej_uniform_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(mlkem_rej_uniform_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(mlkem_rej_uniform_VARIABLE_TIME)
        .text
        .balign 4

S2N_BN_SYMBOL(mlkem_rej_uniform_VARIABLE_TIME):
        CFI_START

// This matches the code in the mlkem-native repository at commit 5bf5679d
// https://github.com/pq-code-package/mlkem-native/blob/5bf5679d/proofs/hol_light/aarch64/mlkem/mlkem_rej_uniform_aarch64_asm.S

        mov x7, #0x1                // =1
        movk x7, #0x2, lsl #16
        movk x7, #0x4, lsl #32
        movk x7, #0x8, lsl #48
        mov v31.d[0], x7
        mov x7, #0x10               // =16
        movk x7, #0x20, lsl #16
        movk x7, #0x40, lsl #32
        movk x7, #0x80, lsl #48
        mov v31.d[1], x7
        movi v4.16b, #0x1
        shl v28.4s, v31.4s, #0x10
        ushr v28.4s, v28.4s, #0x10
        ushr v29.4s, v31.4s, #0x10
        mul v28.4s, v28.4s, v4.4s
        mul v29.4s, v29.4s, v4.4s
        mov w4, #0xd01              // =3329
        dup v30.8h, w4
        mov x7, #0x100              // =256
        movk x7, #0x403, lsl #16
        movk x7, #0x706, lsl #32
        movk x7, #0xa09, lsl #48
        mov x11, #0xd0c             // =3340
        movk x11, #0x100f, lsl #16
        movk x11, #0x1312, lsl #32
        movk x11, #0x1615, lsl #48
        fmov d20, x7
        mov v20.d[1], x11
        movi v4.16b, #0x1
        movi v5.16b, #0x8
        add v21.16b, v20.16b, v4.16b
        add v22.16b, v20.16b, v5.16b
        add v23.16b, v22.16b, v4.16b
        mov x9, #0x0                // =0
        cmp x2, #0x30
        b.lo Lmlkem_rej_uniform_VARIABLE_TIME_block16

Lmlkem_rej_uniform_VARIABLE_TIME_loop48:
        cmp x9, #0xe0
        b.hi Lmlkem_rej_uniform_VARIABLE_TIME_block16
        sub x2, x2, #0x30
        ld1 { v0.16b, v1.16b }, [x1], #32
        ld1 { v2.16b }, [x1], #16
        tbl v4.16b, { v0.16b, v1.16b }, v20.16b
        tbl v5.16b, { v1.16b, v2.16b }, v22.16b
        tbl v6.16b, { v0.16b, v1.16b }, v21.16b
        tbl v7.16b, { v1.16b, v2.16b }, v23.16b
        bic v4.8h, #0xf0, lsl #8
        bic v5.8h, #0xf0, lsl #8
        ushr v6.8h, v6.8h, #0x4
        ushr v7.8h, v7.8h, #0x4
        zip1 v16.8h, v4.8h, v6.8h
        zip2 v17.8h, v4.8h, v6.8h
        zip1 v18.8h, v5.8h, v7.8h
        zip2 v19.8h, v5.8h, v7.8h
        cmhi v4.8h, v30.8h, v16.8h
        cmhi v5.8h, v30.8h, v17.8h
        cmhi v6.8h, v30.8h, v18.8h
        cmhi v7.8h, v30.8h, v19.8h
        trn1 v4.16b, v4.16b, v5.16b
        trn1 v5.16b, v6.16b, v7.16b
        trn2 v6.8h, v4.8h, v5.8h
        trn1 v4.8h, v4.8h, v5.8h
        and v4.16b, v4.16b, v28.16b
        and v6.16b, v6.16b, v29.16b
        add v4.4s, v4.4s, v6.4s
        uaddlv d0, v4.4s
        fmov x15, d0
        ubfx x12, x15, #0, #8
        ubfx x13, x15, #8, #8
        ubfx x14, x15, #16, #8
        ubfx x15, x15, #24, #8
        ldr q24, [x3, x12, lsl #4]
        ldr q25, [x3, x13, lsl #4]
        ldr q26, [x3, x14, lsl #4]
        ldr q27, [x3, x15, lsl #4]
        cnt v4.16b, v4.16b
        uaddlv d0, v4.4s
        fmov x15, d0
        ubfx x12, x15, #0, #4
        ubfx x13, x15, #8, #4
        ubfx x14, x15, #16, #4
        ubfx x15, x15, #24, #4
        tbl v16.16b, { v16.16b }, v24.16b
        tbl v17.16b, { v17.16b }, v25.16b
        tbl v18.16b, { v18.16b }, v26.16b
        tbl v19.16b, { v19.16b }, v27.16b
        st1 { v16.8h }, [x0]
        add x0, x0, x12, lsl #1
        st1 { v17.8h }, [x0]
        add x0, x0, x13, lsl #1
        st1 { v18.8h }, [x0]
        add x0, x0, x14, lsl #1
        st1 { v19.8h }, [x0]
        add x0, x0, x15, lsl #1
        add x12, x12, x13
        add x14, x14, x15
        add x9, x9, x12
        add x9, x9, x14
        cmp x2, #0x30
        b.hs Lmlkem_rej_uniform_VARIABLE_TIME_loop48

Lmlkem_rej_uniform_VARIABLE_TIME_block16:
        cmp x2, #0x18
        b.lo Lmlkem_rej_uniform_VARIABLE_TIME_return
        cmp x9, #0xf0
        b.hi Lmlkem_rej_uniform_VARIABLE_TIME_scalar_loop
        sub x2, x2, #0x18
        ld1 { v0.16b }, [x1], #16
        ld1 { v1.8b }, [x1], #8
        tbl v4.16b, { v0.16b, v1.16b }, v20.16b
        tbl v5.16b, { v0.16b, v1.16b }, v21.16b
        bic v4.8h, #0xf0, lsl #8
        ushr v5.8h, v5.8h, #0x4
        zip1 v16.8h, v4.8h, v5.8h
        zip2 v17.8h, v4.8h, v5.8h
        cmhi v4.8h, v30.8h, v16.8h
        cmhi v5.8h, v30.8h, v17.8h
        and v4.16b, v4.16b, v31.16b
        and v5.16b, v5.16b, v31.16b
        uaddlv s0, v4.8h
        uaddlv s1, v5.8h
        fmov w12, s0
        fmov w13, s1
        ldr q24, [x3, x12, lsl #4]
        ldr q25, [x3, x13, lsl #4]
        cnt v4.16b, v4.16b
        cnt v5.16b, v5.16b
        uaddlv s0, v4.8h
        uaddlv s1, v5.8h
        fmov w12, s0
        fmov w13, s1
        tbl v16.16b, { v16.16b }, v24.16b
        tbl v17.16b, { v17.16b }, v25.16b
        st1 { v16.8h }, [x0]
        add x0, x0, x12, lsl #1
        st1 { v17.8h }, [x0]
        add x0, x0, x13, lsl #1
        add x9, x9, x12
        add x9, x9, x13

Lmlkem_rej_uniform_VARIABLE_TIME_scalar_loop:
        cmp x9, #0x100
        b.hs Lmlkem_rej_uniform_VARIABLE_TIME_return
        cbz x2, Lmlkem_rej_uniform_VARIABLE_TIME_return
        ldrb w5, [x1]
        ldrb w7, [x1, #0x1]
        ldrb w6, [x1, #0x2]
        add x1, x1, #0x3
        sub x2, x2, #0x3
        bfi w5, w7, #8, #4
        lsr w7, w7, #4
        orr w6, w7, w6, lsl #4
        cmp w5, w4
        b.hs Lmlkem_rej_uniform_VARIABLE_TIME_second_sample
        strh w5, [x0], #0x2
        add x9, x9, #0x1
        cmp x9, #0x100
        b.hs Lmlkem_rej_uniform_VARIABLE_TIME_scalar_loop

Lmlkem_rej_uniform_VARIABLE_TIME_second_sample:
        cmp w6, w4
        b.hs Lmlkem_rej_uniform_VARIABLE_TIME_scalar_loop
        strh w6, [x0], #0x2
        add x9, x9, #0x1
        b Lmlkem_rej_uniform_VARIABLE_TIME_scalar_loop

Lmlkem_rej_uniform_VARIABLE_TIME_return:
        mov x0, x9
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(mlkem_rej_uniform_VARIABLE_TIME)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
